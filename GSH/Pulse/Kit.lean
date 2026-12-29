module

public import GSH.Pulse.Family

@[expose] public section

/-!
Order of quantifiers in §§7, 15 and 17. One early choice yields
a uniform trial number and data alphabet. The upper and lower
displacements, period cutoff, guards and all family sizes can
be fixed afterwards.
-/
set_option autoImplicit false
namespace GSH.Pulse
open GSH.High GSH.Scan GSH.Avoider GSH.Mix.Period
open scoped Classical
open GSH.Mix.Phases (product prod_pos)
noncomputable section
variable {A M V C E H : Type} {f : Line A} {r x u : Int}
  {T : Action A M V}

structure Kit {A M V : Type} (T : Action A M V) (C : Type) where
  letters : List A
  elements : List M
  pairs : List (Letters M)
  enum : ∀ x, x∈letters
  mem : ∀ x, x∈elements
  all : ∀ x, x∈pairs
  n : Nat
  large : 4≤n
  B : Table T C n
  ready : Ready B (budget pairs.length)

theorem kit (ha : Listed A) (hm : Listed M) (hv : Listed V)
    (hc : Listed C) (c₀ : C) (T : Action A M V) (add : ∀ x y, ∃ z, T.plus x z=y) :
    Nonempty (Kit T C) := by
  obtain ⟨pairs,all⟩ := hm.prod listBool
  obtain ⟨n,size,B,ready⟩ := choose hm hv hc c₀ T add (budget pairs.length)
  obtain ⟨letters,al⟩ := ha
  obtain ⟨elements,ok⟩ := hm
  exact ⟨⟨letters,elements,pairs,al,ok,all,n,size,B,ready⟩⟩

namespace Kit
variable (K : Kit T C)

abbrev k : Nat := K.letters.length
abbrev m : Nat := K.pairs.length
abbrev τ : Int := product K.elements.length
abbrev D := GSH.Late.Data K.n M
abbrev Base := Data M K.D K.n K.m
abbrev Front := Seal M K.n
abbrev Frame (E : Type) := Physical.Frame A E K.n K.τ K.k

theorem smallA : Mix.Small (fun _ : A => True) K.k :=
  ⟨_,Nat.le_refl _,fun _ _ => K.enum _⟩
theorem smallM : Mix.Small (fun _ : M => True) K.elements.length :=
  ⟨_,Nat.le_refl _,fun _ _ => K.mem _⟩

theorem listedBase : Listed K.Base := listData ⟨_,K.mem⟩ (GSH.Late.listed ⟨_,K.mem⟩ _) _ _
theorem listedFront : Listed K.Front := listSeal ⟨_,K.mem⟩ _

def markers (F : High.Frame K.n K.τ K.k) : Markers A F :=
  fun i => Classical.choice (Mix.Keys.ranks K.smallA (F.lev (i+1)).d)

def core (J : K.Frame E) (get : E → K.Base) : Core T E K.D C K.n K.m K.τ K.k :=
  let Z := K.markers J.toFrame
  ⟨J,Z,Classical.choice (Physical.displaceLate T K.smallM Z),K.B,get,K.pairs,K.all,rfl,
    fun _ => (T.unit,false),K.ready⟩

theorem choose_ordinary (J : K.Frame E) (get : E → K.Base)
    (act : Physical.Info K.n E → Physical.Info K.n E → Directed C V H)
    (p q : Extra C V H M K.n) (f : Line A) (t : Int) (c : Offer C V) :
    let G := K.core J get
    let R := arrange p q (G.recorded act (J.read t))
    ∃ j, Nonempty (Choice G.Y G.B R J.D c f t (track G.Z f t) j K.m) := by
  let G := K.core J get
  exact G.ordinary_choice (arranged p q (G.allowance act _)) f t c

theorem choose_extra (J : K.Frame E) (get : E → K.Base) (t : Int)
    {U : Int → Int → Prop} {q l : Int} {g : Line A}
    (s : Sweep J.toFrame f g q l r x U)
    (mode : ValidMode J.toFrame (track (K.core J get).Z f t) q l r u) :
    Nonempty (ExtraChoice T (K.core J get).Z K.D J.D f t u U K.m) :=
  supply_extra T K.smallM (spec (K.core J get).Z f t) s mode (K.core J get).seed
    J.D K.pairs K.all

end Kit
end
end GSH.Pulse
