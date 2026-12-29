module

public import GSH.Mixed.MoveRows

@[expose] public section

/-!
Rows at a non-paying checkpoint. The old positive-age array and
the newly observed rows occupy disjoint age ranges. The old
dedicated row is the only possible shared-age entry.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {p : Param} {q x y z : Int} {e n k t : Nat}
    {h h' : Replacement p} {f g : Field p}
    {U : Beacon.Tables p} {m : Message p}

namespace Archive

abbrev History (p : Param) := Nat → Beacon.Past p → Prop

structure Fits (B : History p) (n : Nat) : Prop where
  proper : ∀ {e r}, B e r → 0<e ∧ e≤n
  space : ∀ e, Mix.Small (B e) 99

def shelf (h : Replacement p) (x y : Int) (B : History p) (n e : Nat) (f : Field p) :=
  (∃ j g, retained h j g ∧ j+n=e ∧ moved x y g=f) ∨
  (∃ r, B e r ∧ localField y r=f)

variable {B : History p} {ρ : Recent p}

theorem bounded (fit : Fits B n) (h : Replacement p) (x y : Int) (e : Nat) :
    Mix.Small (shelf h x y B n e) 100 := by
  rcases Nat.lt_trichotomy e n with lt|eq|lt
  · apply ((fit.space e).image (localField y) |>.mono (by decide)).implies
    rintro a (⟨_,_,_,k,_⟩|r)
    · omega
    exact r
  · apply (((small_zero h).image (moved x y)).or ((fit.space e).image (localField y))).implies
    rintro a (⟨j,g,a,b,rfl⟩|r)
    · have : j=0 := by omega
      subst j;exact .inl ⟨g,a,rfl⟩
    exact .inr r

  apply ((small h (e-n)).image (moved x y)).implies
  rintro a (⟨j,g,a,b,rfl⟩|⟨r,br,_⟩)
  · rw [show e-n=j by omega]
    exact ⟨g,a,rfl⟩
  exact (Nat.not_lt_of_ge (fit.proper br).2 lt).elim

theorem list_row {P : Field p → Prop} (fit : Mix.Small P 100) :
    ∃ f : Fin 100 → Option (Field p), ∀ a, (∃ i, f i=some a) ↔ P a := by
  obtain ⟨l,u,h⟩ := fit
  let z := l.filter (fun a => decide (P a))
  have le : z.length≤100 := Nat.le_trans (List.length_filter_le _ _) u
  have zz : ∀ a, a∈z ↔ P a := by
    intro a
    simp only [z,List.mem_filter,decide_eq_true_eq,and_iff_right_of_imp (h a)]
  refine ⟨fun i => z[i.val]?,?_⟩
  intro a
  rw [←zz]
  exact ⟨fun ⟨_,k⟩ => List.mem_of_getElem? k,fun k => by
    obtain ⟨i,u,rfl⟩ := List.getElem_of_mem k
    exact ⟨⟨i,by omega⟩,List.getElem?_eq_getElem u⟩⟩

structure Copied (h : Replacement p) (x y : Int) (B : History p)
    (n : Nat) (v : Replacement p) : Prop where
  all : ∀ {e f}, e≤capacity p → (retained v e f ↔ shelf h x y B n e f)

theorem prepare (fit : Fits B n) (h : Replacement p) (x y : Int) (ρ : Recent p) :
    ∃ v, Copied h x y B n v ∧ v.recent=ρ := by
  have each := fun j => list_row (bounded fit h x y (j+1))
  let rows := fun k : Cell p => (each k.1.val).choose k.2
  let dedicated := if n=0 then h.dedicated.map (fun r => r.shift (y-x)) else none
  let v : Replacement p := ⟨rows,dedicated,none,ρ⟩
  refine ⟨v,⟨?_⟩,rfl⟩
  rintro (_|e) f le
  · rw [retained_zero]
    change f.always=true ∧ dedicated=_ ↔ _
    unfold dedicated
    constructor
    · rintro ⟨a,b⟩
      split at b
      · next hn =>
        obtain ⟨r,hf,u⟩ := Option.map_eq_some_iff.mp b
        refine .inl ⟨0,⟨r,true⟩,.inr ⟨rfl,rfl,hf⟩,by omega,?_⟩
        cases f
        simp only [moved,Field.mk.injEq]
        exact ⟨u,a.symm⟩
      contradiction
    rintro (⟨j,g,a,b,rfl⟩|⟨r,br,_⟩)
    · have j0 : j=0 := by omega
      subst j
      have h0 := retained_zero.mp a
      rw [ite_eq_left (show n=0 by omega),h0.2]
      exact ⟨h0.1,rfl⟩
    exact (Nat.lt_irrefl _ (fit.proper br).1).elim

  rw [←(each e).choose_spec f]
  constructor
  · rintro (⟨⟨⟨j,_⟩,i⟩,a,b⟩|⟨b,_⟩)
    · have : j=e := by simpa using (Nat.succ.inj b).symm
      subst j;exact ⟨i,a⟩
    contradiction
  rintro ⟨i,u⟩
  exact .inl ⟨⟨⟨e,le⟩,i⟩,u,rfl⟩

end Archive
end
end GSH.Mixed.Cold
