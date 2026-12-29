module

public import GSH.Vetting.Center

@[expose] public section

set_option autoImplicit false
namespace GSH.Vetting
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall Incidence Beacon
open scoped Classical
noncomputable section

variable {A M V Aux E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j k a r q m h n b origin costs anchor : Nat}
    {U : Tables p} {D : Ports U n}
    {t u : Incidence.Program A M V D b Aux g.d}
    {l z w y e v l' z' e' w' : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {S : Bidding.Screen t L} {miss : Nat → Prop} {δ x x' : Int}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
open Bidding
open Mix.Residues

abbrev PastKey (U : Tables p) :=
  U.Point ⊕ U.Point × Color p × Mask p

def key (U : Tables p) (i : Int) : Beacon.Back p → PastKey U
  | .single m => .inl (U.unit (m-i))
  | .right m v Z => .inr (U.unit (m-i),v,Z)

def history (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d)
    (i costs : Nat) (x : PastKey U) :=
  ∃ b, (departing F t i costs).backs b ∧ key U i b=x

theorem transported {m m' : Int} (origin : EqAt U δ x x')
    (eq : U.unit (m-x)=U.unit (m'-x')) :
    EqAt U δ m m' := by
  have a := congr_add ((U.unit_eq _ _).mp eq) origin
  rwa [Int.sub_add_cancel,show m'-x'+(x'-δ)=m'-δ by omega] at a

theorem identified {m m' : Beacon.Back p} (origin : EqAt U δ x x')
    (eq : key U x m=key U x' m') : WAt U δ m m' := by
  cases m <;> cases m' <;> simp only [key,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at eq
  · exact .single (transported origin eq)
  · cases eq
  · cases eq
  obtain ⟨a,rfl,rfl⟩ := eq
  exact .right (transported origin a) _ _

theorem moves (known : WestReading F t u i) :
    history F t i costs=history F u i costs := by
  unfold history
  rw [show (departing F t i costs).backs=(departing F u i costs).backs from
    known.backs (anchor:=i) (miss:=fun _ => False) costs]

def Cover (S : Bidding.Screen t L) (V₀ : Bidding.Screen u L) (δ : Int) :=
  ∀ m, S.backs m → ∃ m', V₀.backs m' ∧ WAt U δ m m'

theorem covers (origin : EqAt U δ i j)
    (eq : history F t i costs=history F u j costs)
    (x y : Nat) (miss miss' : Nat → Prop) :
    Cover (screen F t miss i x costs) (screen F u miss' j y costs) δ := by
  intro m p
  have inList : history F t i costs (key U i m) := ⟨m,p,rfl⟩
  rw [eq] at inList
  obtain ⟨m',q,match₀⟩ := inList
  exact ⟨m',q,identified origin match₀.symm⟩

def AheadCover (S : Bidding.Screen t L) (V₀ : Bidding.Screen u L) (δ : Int) :=
  ∀ m, S.fronts m → ∃ m', V₀.fronts m' ∧ EAt U δ m m'

theorem preserve {V₀ : Bidding.Screen u L} {goal goal' : Target p}
    (old : Cover S V₀ δ) (new : AheadCover S V₀ δ)
    (trans : ItemAt U δ goal goal') (paid : U.admissible V₀.backs V₀.fronts goal') :
    U.admissible S.backs S.fronts goal := by
  constructor
  · intro m yes
    obtain ⟨_,v,c⟩ := old _ yes
    exact (trans.past c).mpr (paid.1 _ v)
  intro m yes
  obtain ⟨_,v,c⟩ := new _ yes
  exact (trans.tests c).mpr (paid.2 _ v)

end
end GSH.Vetting
