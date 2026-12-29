module

public import GSH.Bridging.Filed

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

structure Center (S : Bidding.Screen t L) (e : PortRef A M V D b Aux g.d) : Prop where
  known : e.Known L t
  old : ∀ l : PortRef A M V D b Aux g.d, l.Known L t → S.old l.output → l.output<e.output
  new : ∀ l : PortRef A M V D b Aux g.d, l.Known L t → S.new l.output → e.output<l.output

theorem center (pos : FirstRole L t i e) (on : miss e.output) :
    Center (screen F t miss i anchor h) e := by
  refine ⟨pos.known,fun _ _ h => Nat.lt_trans h.1 pos.later,?_⟩
  intro l yes next
  have le := pos.first l yes (Nat.le_of_lt next.1)
  exact Nat.lt_of_le_of_ne le (fun a => next.2.1 (a ▸ on))

variable (r₀ : Center S e) (slot : RawSlot L t l z) (side : l=e ∨ z=e)
include r₀ slot side

theorem checked (large : 3*g.d<L) :
    Screen.check t L S.sees l z ↔ U.admissible S.backs S.fronts (l.item z).goal := by
  have lo : l.output≤e.output := by rcases side with rfl|rfl <;> first | exact Nat.le_refl _ | exact slot.ends.2.2
  have hi : e.output≤z.output := by rcases side with rfl|rfl <;> first | exact Nat.le_refl _ | exact slot.ends.2.2
  constructor
  · intro ok
    constructor
    · rintro _ ⟨w,k,h,rfl⟩
      have early := r₀.old _ k h
      by_cases lt : w.output<l.output
      · exact (ok w k (.inl h)).1 lt
      rcases slot with ⟨_,rfl⟩|mate
      · omega
      have eq : l.output=w.output := Nat.le_antisymm (by omega)
        (Nat.le_of_not_gt (by intro le;have := mate.first large k le;omega))
      have same := mate.1.same k (by omega) eq
      subst w
      rw [PortRef.item,ite_eq_right (Nat.ne_of_lt (mate.order (by omega)))]
      simp [Record.pair,PortRef.back,Record.back,mate.roles.2.1,Tables.past]
    rintro _ ⟨w,k,h,rfl⟩
    have late := r₀.new _ k h
    by_cases lt : z.output<w.output
    · exact (ok w k (.inr h)).2 lt
    rcases slot with ⟨_,rfl⟩|mate
    · omega
    have eq : z.output=w.output := Nat.le_antisymm (mate.first large k (by omega)) (by omega)
    have same := mate.2.1.same k (by omega) eq
    subst w
    rw [PortRef.item,ite_eq_right (Nat.ne_of_lt (mate.order (by omega)))]
    simp [Record.pair,PortRef.ahead,Record.ahead,mate.roles.2.2.1,Tables.tests]
  intro ok w k part
  rcases part with old|lat
  · have := r₀.old _ k old
    exact ⟨fun _ => ok.1 _ ⟨_,k,old,rfl⟩,fun _ => by omega⟩
  have := r₀.new _ k lat
  exact ⟨fun _ => by omega,fun _ => ok.2 _ ⟨_,k,lat,rfl⟩⟩

end
end GSH.Vetting
