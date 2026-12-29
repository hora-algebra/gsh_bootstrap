module

public import GSH.Bidding.Field
public import GSH.Mixed.Geom.RecordPair

@[expose] public section

/-! On a physical high contact only a crossing active
declaration is missing from the raw comparison lists. -/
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

theorem ramp_cost {u z : Incidence.Program A M V D b Aux g.d}
    {f : Frame A M (Record D M V b Aux) g.d} (h : Ramp W source u f z) :
    W.cost (slot s u f)≤W.cost source+200*s.δ := by
  have a := h.calm.cost
  have b := (h.arrives.strip (i:=headAt u) (by have := W.space.facts;omega)).through
    W.signals (Nat.le_of_lt (Nat.lt_trans h.arrives.slot_before.2.1 h.arrives.slot_before.2.2))
  change W.cost (min (slot s u f) W.stop) ≤ W.cost (headAt u)+150*s.δ at b
  have mn (x : Nat) : W.cost (min x W.stop)=W.cost x := capped W.line s.δ x
  rw [mn] at a b
  omega

def hidden (P₀ : Pins K) (word : Word A)
    (data : Run A → Geom.Prior → Record D M V b Aux)
    (T : Action A M V) (t : Incidence.Program A M V D b Aux g.d)
    (left right j : Nat) :=
  ∃ u : Panel K word T t, u.Actual data ∧ Crossing P₀ u left right ∧ u.ref.output=j

theorem lone : Mix.Small (hidden P₀ word data T t left right) 20 := by
  apply Mix.Small.mono (n:=1) _ (by decide)
  apply Mix.Small.unique
  rintro _ _ ⟨u,act,k,rfl⟩ ⟨v,e,h,rfl⟩
  rw [k.unique h act e]

theorem actual_axis
    (ok : Tape.WellFormed L t)
    (high : HighOrigin P₀ word data (F.actual t ok) start left right finish source)
    (small : θ≤s.g)
    (site : (F.actual t ok).Arrival source (K.coord word right) θ ((F.line t).next source)) :
    Axis F t (hidden P₀ word data T t left right) source
      ((F.actual t ok).offer (K.coord word right) θ) := by
  have e := high.short small
  refine ⟨ok,high.site,Nat.le_of_lt site.later,Nat.le_trans e (Nat.add_le_add_left (by omega) _),lone,?_⟩
  rintro a _ ⟨u,_,h,y⟩
  rw [←y]
  have calm := high.central h
  refine ⟨?_,ramp_cost calm⟩
  exact Nat.lt_trans calm.boundary.2.1 calm.arrives.slot_before.2.1

end
end GSH.Bidding
