module

public import GSH.Mixed.Geom.EastScreen

@[expose] public section

/-! Relative costs and visibility agree throughout the right
uncut region. No spacing congruence for the next action is used
when comparing the cost of two sites. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {P Q : Line} {n₀ m₀ : Nat}
variable {source anchor length : Nat} {cut : Int} {vis : Int → Prop}
variable {miss : Nat → Prop}
variable {K : Geom.Control R} {P₀ : Pins K} {word : Word A}
  {data : Run A → Geom.Prior → Record D M V b Aux}
  {start left right finish θ : Nat}
  {W : Timeline T R s C L (Record D M V b Aux)}
variable {ok : Tape.WellFormed L t}
variable {t' : Incidence.Program A M V D b Aux g.d}
  {ok' : Tape.WellFormed L t'} {word' : Word A}
  {data' : Run A → Geom.Prior → Record D M V b Aux}
  {miss' : Nat → Prop} {source' anchor' left' right' : Nat}
  {a' c' m' : PortRef A M V D b Aux g.d}
  {u₀ : Panel K word T t} {u₁ : Panel K word' T t'}
variable {W' : Timeline T R s C L (Record D M V b Aux)} {i' j' : Nat}
namespace Reading
variable (h₀ : Shield W W' i i')
include h₀


theorem ticks (late : s.δ+200*s.R≤k) :
    W.line.tick s.δ (i+k)=W'.line.tick s.δ (i'+k) := by
  rw [Line.tick_suffix (P:=W.line) h₀.left,Line.tick_suffix (P:=W'.line) h₀.right,
    Line.tick,Line.tick,h₀.pick late,h₀.bounds]

theorem charge₀ (late : s.δ+200*s.R≤r) (lo : r≤k) :
    W.cost (i+k)+W'.cost (i'+r)=W'.cost (i'+k)+W.cost (i+r) := by
  unfold Timeline.cost
  induction lo with
  | refl => exact Nat.add_comm _ _
  | @step k le ih =>
    rw [Nat.add_succ,Nat.add_succ,Line.clock_succ,Line.clock_succ,
      ticks h₀ (Nat.le_trans late le)]
    omega

theorem charge (l : s.δ+200*s.R≤r) (u : s.δ+200*s.R≤k) :
    W.cost (i+k)+W'.cost (i'+r)=W'.cost (i'+k)+W.cost (i+r) := by
  rcases Nat.le_total r k with le|le
  · exact charge₀ h₀ l le
  have := charge₀ h₀ u le
  omega

omit h₀ in
theorem low (W : Timeline T R s C L (Record D M V b Aux)) (i θ : Nat) :
    i+s.δ+200*s.R≤W.offer i θ ∨ W.stop≤W.offer i θ := by
  have bound : min (GSH.Sites.front s i θ) W.stop≤W.offer i θ := (search _ _ _).lower
  unfold GSH.Sites.front at bound
  omega

theorem offer_cost (θ : Nat) (late : i+s.δ+200*s.R≤j)
    (eq : j+i'=j'+i) :
    W.cost j+W'.cost (W'.offer i' θ)=W'.cost j'+W.cost (W.offer i θ) := by
  have same := Shield.offer_same θ h₀
  by_cases l : i+s.δ+200*s.R≤W.offer i θ
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i≤j by omega)
    have jeq : j'=i'+k := by omega
    let r := W.offer i θ-i
    have u : W.offer i θ=i+r := by unfold r;omega
    have v : W'.offer i' θ=i'+r := by omega
    rw [jeq,u,v]
    exact charge h₀ (by omega) (by omega)
  have stop := h₀.stop
  unfold Timeline.cost
  rw [←capped W.line _ j,←capped W'.line _ j',←capped W.line _ (W.offer i θ),
    ←capped W'.line _ (W'.offer i' θ)]
  have b := (low W i θ).resolve_left l
  have e : W.line.bound=W.stop := rfl
  have f : W'.line.bound=W'.stop := rfl
  rw [Nat.min_eq_right (show W.line.bound≤j by omega),
    Nat.min_eq_right (show W'.line.bound≤W'.offer i' θ by omega),
    Nat.min_eq_right (show W'.line.bound≤j' by omega),
    Nat.min_eq_right (show W.line.bound≤W.offer i θ by omega)]
  exact Nat.add_comm _ _

end Reading
end
end GSH.Bidding
