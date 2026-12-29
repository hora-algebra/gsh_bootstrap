module

public import GSH.Bidding.Axis

@[expose] public section

/-! The same two references suffice both for necessity
and for covering all the comparison witnesses in the
sender's packing interval. -/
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
namespace Axis
variable (E : Axis F t miss source anchor)
include E

theorem both (k : a.Known L t) (v : within F t source (reach h+150) a.output)
    (yes : ¬miss a.output) : (screen F t miss source anchor h).sees a.output := by
  have := E.later
  have := E.soon
  have cap := Nat.mul_le_mul_right s.δ (show reach h+150+200≤spread h by have := scale h;omega)
  rw [Nat.add_mul] at cap
  rcases Nat.lt_or_gt_of_ne (E.apart k) with lt|lt
  · exact .inl ⟨lt,show within F t source (spread h) a.output by unfold within distance at *;omega⟩
  exact .inr ⟨lt,yes,show within F t anchor (spread h) a.output by unfold within distance at *;omega⟩

theorem over (h : Nat) :
    (screen F t miss source anchor h).Over (catalog F t) miss s.δ h (clockAt F t source) := by
  refine ⟨fun a c q => ⟨trivial,E.shoot q.1.ends.1 q.2.1⟩,E.few,?_⟩
  intro a c x y
  change within F t source (reach h) a.output at y
  have e := x.1.small F E.valid
  refine ⟨E.both x.1.ends.1 ?_,E.both x.1.ends.2.1 ?_⟩ <;>
    unfold within distance at * <;> rw [Nat.add_mul] <;> omega

theorem timed (h : Nat) (later : Opportunity.radius h*s.δ+clockAt F t source<
    clockAt F t (F.stop t)) :
    (screen F t miss source anchor h).Timed F h (clockAt F t source) := by
  refine ⟨fun _ e => E.shoot e.choose_spec.1.ends.1 e.choose_spec.2.1,?_⟩
  intro a c u _ bad _
  have q : bill F t a.output≤clockAt F t source+Opportunity.radius h*s.δ :=
    (E.shoot u.choose_spec.1.ends.1 u.choose_spec.2.1).2
  have due : clockAt F t (F.stop t)≤bill F t a.output :=
    (F.line t).ordered _ bad
  omega

theorem limited (bound : Screen.cap h≤p.B)
    (later : Opportunity.radius h*s.δ+clockAt F t source<clockAt F t (F.stop t)) :
    Mix.Small (fun x => (screen F t miss source anchor h).onWest x ∨
      (screen F t miss source anchor h).onEast x) p.B :=
  (E.timed h later).fits E.valid F.opening_size bound

omit E in
theorem ready (E : Axis F (Journal.erase w) miss source anchor) (h : Nat) :
    (screen F (Journal.erase w) miss source anchor h).Positioned F h source :=
  ⟨fun _ _ f => f.1, fun _ _ f => f.1,fun _ _ f => E.seen f,fun _ _ k x y =>
    ⟨E.include_target k.ends.1 x,E.include_target k.ends.2.1 y⟩⟩

end Axis
end
end GSH.Bidding
