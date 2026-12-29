module

public import GSH.Mix.Passive
public import GSH.Mix.SparseAddresses

@[expose] public section

/-!
Constructive per-module filter kit for §2.6. Given injective bounded
binary ranks for concrete tags and external vectors, all the filter
coordinates are provided. The setup interface can also be used with
any other sufficiently small finite code family.
-/

set_option autoImplicit false
namespace GSH.Mix.Filters
open GSH.Mix.Carry GSH.Mix.Holes GSH.Mix.External

variable {A Λ F X I : Type} {H G L : Nat} {d δ : Int}

def width (δ : Int) (s : Nat) := (2*δ+1).toNat ^ s
def radixPart (δ : Int) := 200*(δ+1)+1

theorem radix_ok (p : 0<δ) : Size (radixPart δ) (2*δ) := by
  unfold radixPart
  exact ⟨by omega,by omega,by omega⟩

theorem fin_cover (s : Nat) : Small (fun _ : Fin s => True) s := by
  have nums : Small (fun i : Nat => i<s) s :=
    ⟨List.range _,by simp,fun _ h => List.mem_range.mpr h⟩
  exact nums.inverse Fin.val (fun i _ => i.isLt) (fun _ _ _ _ h => Fin.ext h)

structure Blueprint (A Λ F X I : Type) (H G : Nat) (δ : Int) where
  place : List I
  full : ∀ i, i ∈ place
  box : Box Λ I
  book : Book X I
  inside : box.inside (fun i => base δ (book.max i))
  name : A → F
  claim : A → Λ
  tag : A → Nat
  tag_inj : ∀ x y, tag x=tag y → x=y
  tag_max : ∀ x, tag x<2^H
  ext : Λ → Nat
  ext_inj : ∀ x y, ext x=ext y → x=y
  ext_max : ∀ x, ext x<2^G

namespace Blueprint
variable (b : Blueprint A Λ F X I H G δ)

abbrev span := width δ b.place.length
abbrev Digit := Slot F (Fin H) (Fin G) b.span (radixPart δ)

def make : Setup A Λ F (Fin H) (Fin G) X I b.span δ where
  box := b.box
  book := b.book
  names := {
    tag := SparseAddresses.binary b.tag b.tag_inj b.tag_max
    ext := SparseAddresses.binary b.ext b.ext_inj b.ext_max
    name := b.name
    claim := b.claim
    near := b.box.near (fun i => base δ (b.book.max i)) δ
    width := fun l => b.box.width b.inside b.place b.full l δ
  }
  meaning := fun _ _ => Iff.rfl

theorem count (labels : Small (fun _ : F => True) L) :
    Small (fun _ : b.Digit => True) (cost b.span H G L (radixPart δ)) :=
  slot_bound _ _ (fin_cover _) (fin_cover _) labels

theorem ordinary (p : 0<δ) (i : b.Digit) (x : A) :
    let r := b.make.names.role i x
    let d := radixPart δ
    (∀ a, Role.left d r a → -order d<a ∧ a<order d) ∧
    (∀ a, Role.right d r a → -order d<a ∧ a<order d) ∧
    (∀ t, (∃ a b, Role.left d r a ∧ Role.right d r b ∧ a+b=t) ↔ 0≤t ∧ t<order d) := by
  have pos := (radix_ok p).dp
  have ok := b.make.names.role_ok i x
  exact ⟨fun _ h => Role.left_bounded pos ok h,
    fun _ h => Role.right_bounded pos ok h, Role.sums pos _⟩

theorem selection (i : b.Digit) :
    Small (fun a => ∃ x, b.make.names.role i x≠.blank ∧ b.name x=a) 14 :=
  b.make.names.labels i

theorem first (p : 0<δ) (v w u : A) (l : Λ) (Z : b.Digit → Int)
    (far : ¬b.make.names.near l (b.claim v))
    (right : ∀ i, Role.right (radixPart δ) (b.make.names.role i v) (Z i)) :
    ¬b.make.names.witness (2*δ) l Z w u none :=
  b.make.names.passive_left (radix_ok p) far right

theorem second {J : Type} (p : 0<δ) (test : J → Λ → Prop)
    (sep : ∀ i j l m, i≠j → test i l → test j m → b.make.names.separated l m)
    (Z : b.Digit → Int) :
    Small (fun i => ∃ l, test i l ∧ b.make.names.crowded (2*δ) l Z) 69 :=
  b.make.names.loss (radix_ok p) test sep Z

theorem rejection {J : Type} (p : 0<δ) (l₀ : Λ) (Z₀ : b.Digit → Int)
    (copy : J → X) (distinct : ∀ i j, copy i=copy j → i=j) :
    Small (fun j => b.make.reject (copy j) l₀ Z₀) 69 :=
  b.make.loss_by_copy (radix_ok p) l₀ Z₀ copy distinct

end Blueprint

/-- Apply foreign-module vetoes after every candidate has been chosen,
including any designated phase or table data. -/
theorem reserve {T J : Type} (others : List T) (bad : T → J → Prop)
    (each : ∀ t, t ∈ others → Small (bad t) 69)
    {pool : List J} (nd : pool.Nodup) (c : Nat)
    (size : others.length*69+c ≤ pool.length) :
    ∃ good : List J, good.Nodup ∧ c≤good.length ∧
      ∀ j, j ∈ good → j ∈ pool ∧ ∀ t, t ∈ others → ¬bad t j := by
  classical
  let lost := fun j => ∃ t, t ∈ others ∧ bad t j
  have budget : Small lost (others.length*69) := Small.overList others each
  let good := pool.filter (fun j => decide (¬lost j))
  have ok : Small (fun j => j ∈ good) good.length := ⟨good,by omega,fun _ h => h⟩
  have count := (budget.or ok).test nd (by
    intro j hj
    by_cases no : lost j
    · exact Or.inl no
    · exact Or.inr (List.mem_filter.mpr ⟨hj,decide_eq_true no⟩))
  refine ⟨good,List.filter_sublist.nodup nd,by omega,?_⟩
  intro j hj
  have h := List.mem_filter.mp hj
  exact ⟨h.1,fun t ht fail => (of_decide_eq_true h.2) ⟨t,ht,fail⟩⟩

end GSH.Mix.Filters
