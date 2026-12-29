module

public import GSH.Mixed.USource

@[expose] public section

/-!
The right low order counts from its first actual post, even
for an unlike pair opening earlier. The dummy at the output
when no site remains is a non-site. It can only contribute to
a terminal through the end of the segment.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open GSH.Dispatch Journal
variable {H E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {t t' : Incidence.Program α M V D₀ b Aux g.d}

def portPost (P : Line) (i : Nat) :=
  if P.pick i<P.bound then P.pick i else i

theorem le_portPost (P : Line) (i : Nat) : i≤portPost P i := by
  have lo : min i P.bound≤P.pick i := (search _ _ _).lower
  unfold portPost;split <;> omega

namespace Almanac
variable (F)

def vSite (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat) :=
  WellFormed L t ∧ portPost (F.line t) i=j

theorem v_site : Arc F.vSite := by
  have x := F.cold.toTiming.after 0
  apply (x.two (x.after.left.two ((Arc.literal F.cold.regular).two
    (Arc.delta 0) And) (fun a b => ¬a ∧ b)) Or).iff
  intro t i j _ _
  simp only [vSite,Nat.add_zero]
  constructor
  · rintro (⟨g,b,rfl⟩|⟨absent,g,rfl⟩)
    · exact ⟨g,ite_eq_left b⟩
    refine ⟨g,ite_eq_right (fun bad => ?_)⟩
    apply absent
    have lo : min i (F.line t).bound ≤ (F.line t).pick i := (search _ _ _).lower
    exact ⟨_,by omega,F.inside g bad,g,bad,rfl⟩
  rintro ⟨g,rfl⟩
  unfold portPost
  split
  · next yes => exact Or.inl ⟨g,yes,rfl⟩
  next no =>
    refine Or.inr ⟨?_,g,rfl⟩
    rintro ⟨_,_,_,_,k,rfl⟩
    exact no k

def vArrives (w : Journal α M (Record D₀ M V b Aux) g.d) (i j : Nat) :=
  ∃ k, i≤k ∧ k≤j ∧ PortRef.Owned L (erase w) i k ∧ F.vSite (erase w) k j

theorem v_arrives : Arc F.vArrives :=
  ((PortRef.owned F.ha F.hm F.hd F.length_pos).between F.v_site).erase

variable {F}

theorem v_spec (h : a.Own c L (erase w)) :
    F.vArrives w a.output j ↔ permitted L w ∧ portPost (F.line (erase w)) c.output=j := by
  constructor
  · rintro ⟨k,_,_,x,y⟩
    obtain rfl := h.owned.unique (by have := F.space.facts;omega) x
    exact y
  rintro ⟨g,rfl⟩
  exact ⟨_,h.order,le_portPost _ _,h.owned,g,rfl⟩

end Almanac

namespace CommonSite

theorem same_post (h : CommonSite F r w v q) (e : i≤q) :
    portPost (F.line (erase w)) i=portPost (F.line (erase v)) i := by
  have l := (search (F.line (erase w)).site (F.line (erase w)).bound i).least q
    e h.here.1 h.here.2
  change (F.line (erase w)).pick i≤q at l
  have a := (h.raw.pick i).eq l
  unfold portPost
  rw [ite_eq_left (Nat.lt_of_le_of_lt l (show q<(F.line (erase w)).bound from h.here.1)),
    ←a,ite_eq_left (Nat.lt_of_le_of_lt l (show q<(F.line (erase v)).bound from h.later))]

theorem same_arrival (h : CommonSite F r w v q) (x : a.Own c L (erase w))
    (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q) :
    F.vArrives w a.output j ↔ F.vArrives v a.output j := by
  rw [Almanac.v_spec x,Almanac.v_spec (h.owns x after old),
    h.same_post (Nat.le_of_lt (h.resolved x after old))]
  simp only [h.first,h.second]

end CommonSite
end
end GSH.Mixed.Cold
