module

public import GSH.Bidding.Observe
public import GSH.Mixed.SlotGap

@[expose] public section

/-! Uniform cardinal bounds for two kinds of observations in a
cost interval. The bounds precede the choice of the fine mesh. -/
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

theorem packing {P : H → Prop} (cost : H → Nat) (pos : 0<d)
    (near : ∀ x, P x → distance i (cost x) (r*d))
    (apart : ∀ x y, P x → P y → x≠y → cost x+d≤cost y ∨ cost y+d≤cost x) :
    Mix.Small P (2*r+1) := by
  let idx (x : H) := (cost x+r*d-i)/d
  have bound : Mix.Small (fun j => j<2*r+1) (2*r+1) :=
    ⟨List.range _,by simp,fun _ h => List.mem_range.mpr h⟩
  refine bound.inverse idx ?_ ?_
  · intro x px
    have w := near _ px
    unfold distance at w
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  intro x y px py eq
  have order : ∀ u v, P u → cost u+d≤cost v → idx u<idx v := by
    intro u v pu le
    have w := (near _ pu).1
    have l : cost u+r*d-i+d ≤ cost v+r*d-i := by omega
    have o := Nat.div_le_div_right (c:=d) l
    rwa [Nat.add_div_right _ pos] at o
  apply Classical.byContradiction
  intro ne
  rcases apart _ _ px py ne with lt|lt
  · exact Nat.ne_of_lt (order _ _ px lt) eq
  exact Nat.ne_of_lt (order _ _ py lt) eq.symm

theorem aliveSize {P : Line} (metric : P.Measured d q) (ratio : d≤z*q) :
    Mix.Small (fun j => Alive P j ∧ distance i (P.clock d j) (r*d)) (2*(r*z)+1) := by
  refine packing (i:=i) (P.clock d) metric.positive ?_ ?_
  · rintro _ ⟨_,b⟩
    have := Nat.mul_le_mul_left r ratio
    rw [Nat.mul_assoc]
    unfold distance at *
    omega
  rintro x y ⟨⟨x1,x2⟩,_⟩ ⟨⟨y1,y2⟩,_⟩ ne
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · exact .inl (metric.gap lt y1 x2 y2)
  exact .inr (metric.gap lt x1 y2 x2)

def bill (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (i : Nat) :=
  (F.line t).clock s.δ (i-100*s.δ)

def liveSlot (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d)
    (a : PortRef A M V D b Aux g.d) := a.Known L t ∧ a.atSlot s<F.stop t

theorem apart (ok : Tape.WellFormed L t) (a₀ : liveSlot F t a) (c₀ : liveSlot F t c)
    (early : a.output<c.output) :
    bill F t a.output+40*s.δ≤bill F t c.output := by
  obtain ⟨u,f,v₁,h,_,e,_⟩ := Spot.installed (A:=F.actual _ ok) a₀.1
  obtain ⟨u',f',v',k,_,e',_⟩ := Spot.installed (A:=F.actual _ ok) c₀.1
  rw [←e,←e']
  have live := c₀.2
  unfold PortRef.atSlot at live
  rw [←e'] at live
  exact h.cost_gap k (by omega) live

theorem slotSize (F : Almanac T R s C L (Record D M V b Aux))
    (ok : Tape.WellFormed L t) (large : 0<L) :
    Mix.Small (fun a => liveSlot F t a ∧ distance i (bill F t a.output) (r*s.δ)) (2*r+1) := by
  refine packing (fun a => bill F t a.output) (F.measured t ok).pos (fun _ h => h.2) ?_
  rintro a c ⟨x,_⟩ ⟨y,_⟩ ne
  rcases Nat.lt_trichotomy a.output c.output with lt|eq|lt
  · exact .inl (by have := apart ok x y lt;omega)
  · exact (ne (x.1.same y.1 large eq)).elim
  exact .inr (by have := apart ok y x lt;omega)

end
end GSH.Bidding
