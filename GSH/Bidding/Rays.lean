module

public import GSH.Bidding.Range

@[expose] public section

/-! Every intervening ordinary visit is visible on the arm
starting from the physical anchor. Every earlier output is
separated from the sender even after its end trim. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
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

theorem attend_after (before : Attend P i) (later : Attend P j) (lt : i<j) :
    P.next i≤j := by
  obtain ⟨_,n,e⟩ := Orbit.suffix before later (Nat.le_of_lt lt)
  subst j
  have pos : 1≤n := by cases n with
    | zero => exact (Nat.lt_irrefl _ lt).elim
    | succ n => omega
  exact P.chart.order_time pos i

theorem oldGap (k : c.Known L (Journal.erase w)) (ok : Almanac.permitted L w)
    (visit : Attend (F.changed w) source) (earlier : c.output<source)
    (forward : (source:Int)≤cut) : (s.δ:Int)≤3*(cut-c.dest) := by
  obtain ⟨u,f,v₁,h,_,e,_⟩ := Spot.installed (A:=F.actual _ ok) k
  have after : post s u f v₁≤source := Nat.le_of_not_gt (fun lt =>
    h.void (by have := h.geometry;omega) lt visit.alive.2)
  have := h.geometry
  have := F.space.facts
  have := c.data.val.endTrim.isLt
  have := Incidence.span.bounded c.saved.y
  unfold PortRef.dest PortRef.right Record.atU
  split <;> omega

def shown (P : Line) (δ h anchor : Nat) (x : Int) :=
  ∃ j : Nat, x=j ∧ anchor≤j ∧ Alive P j ∧
    P.clock δ j≤P.clock δ anchor+short h*δ

theorem room (ok : Almanac.permitted L w) (visit : Attend (F.changed w) source)
    (near : F.Prior h w i source) (last : F.Prev w i j)
    (future : source≤anchor) (next : anchor≤(F.changed w).next source) :
    j=source ∨ shown (F.line (Journal.erase w)) s.δ h anchor j := by
  by_cases e : j=source
  · exact .inl e
  have v : Attend (F.changed w) j := last.2.1.1
  have after : source<j := by
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨n,u⟩ := visit.2
    have z := (F.changed w).before_visit u visit.1 (show j<source by omega)
    change block (F.changed w) j < block (F.changed w) source at z
    have y : block (F.changed w) source≤block (F.changed w) i :=
      (F.changed w).label_mono (Nat.le_of_lt near.1)
    have := last.2.2
    omega
  have far := attend_after visit v after
  refine .inr ⟨j,rfl,Nat.le_trans next far,v.alive,?_⟩
  have late : block (F.changed w) j ≤ block (F.changed w) source+h := by
    rw [←last.2.2];exact near.2.2
  have spent := pay_near ok late
  have lo : pay F w source≤pay F w anchor := (F.line _).ordered _ future
  have size := Nat.mul_le_mul_right s.δ (show 100*h+100≤short h by unfold short;omega)
  rw [Nat.add_mul,Nat.mul_assoc] at size
  change pay F w j≤pay F w anchor+_
  omega

theorem seen_bound {E : Type} (metric : P.Measured d q) (ratio : d≤z*q)
    (anchors : E → Nat)
    (early : ∀ u, i≤anchors u)
    (near : ∀ u, P.clock d (anchors u)≤P.clock d i+200*d) :
    Mix.Small (fun x => ∃ u, shown P d h (anchors u) x) (2*((short h+200)*z)+1) := by
  apply ((aliveSize (i:=P.clock d i) (r:=short h+200) metric ratio).image (fun j => (j:Int))).implies
  rintro _ ⟨u,j,rfl,lt,l,c⟩
  refine ⟨_,⟨l,?_⟩,rfl⟩
  have := near u
  have := P.ordered d (Nat.le_trans (early u) lt)
  rw [Nat.add_mul]
  unfold distance
  omega

end
end GSH.Bidding
