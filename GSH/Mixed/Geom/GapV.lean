module

public import GSH.Mixed.Geom.RampV
public import GSH.Activity.Arrival

@[expose] public section

/-! The registered payment path cannot insert another unshortened
visit before the output of the single V on the same panel. -/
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


open GSH.Recall

structure BeforeV (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d) (i j : Nat) : Prop where
  late : i<j
  none : ∀ z : PortRef α M V D₀ b Aux g.d, z.Known L (erase w) → z.output<j → z.output<i
  gap : ∀ l, i<l → l<j → ¬Attend (F.changed w) l
  equal : block (F.changed w) j=block (F.changed w) i

theorem BeforeV.prev (u : BeforeV F w i j) (h : F.RegularArrival w i) :
    F.Prev w j i := ⟨u.late,h,u.equal⟩

theorem before_v {f : Frame α M (Record D₀ M V b Aux) g.d}
    {u x : Incidence.Program α M V D₀ b Aux g.d} {ok : WellFormed L t}
    (h : Ramp (F.actual t ok) i u f x) (text : t=erase w)
    (here : Attend (F.changed w) i) (pending : Pending w i) :
    BeforeV F w i (endAt u f) := by
  subst t
  let A := F.actual (erase w) ok
  let Q := F.changed w
  have late : i<endAt u f := Nat.lt_trans h.boundary.2.1 h.arrives.slot_before.2.1
  have eq : block Q (endAt u f)=block Q i := by
    apply Nat.le_antisymm _ (Q.label_mono (Nat.le_of_lt late))
    obtain ⟨live,m,seen⟩ := here
    rw [Q.visit seen live]
    apply Q.label_le.mpr
    rw [Chart.step_succ,seen]
    change min (endAt u f+1) A.stop≤(route (F.line (erase w)) w).next i
    rw [(pending.after _).successor (Nat.le_refl i)]
    have next : min (post s u f x) A.stop≤(F.line (erase w)).next i := h.reached
    have := h.arrives.slot_before
    omega
  refine ⟨late,?_,?_,eq⟩
  · intro z know prior
    obtain ⟨a,b,c,step,_,out,_⟩ := Spot.installed (A:=A) know
    have early := h.earlier _ (step.output.active step.active) (by omega)
    have := step.geometry
    have := F.space.facts
    exact Nat.lt_of_not_ge fun bad => step.void (by omega) (by omega) h.site
  intro l lo hi marked
  obtain ⟨live,m,next⟩ := marked
  have lower := Q.before_visit next live lo
  have upper : block Q l≤block Q (endAt u f) := Q.label_mono (Nat.le_of_lt hi)
  exact Nat.not_le_of_lt lower (Nat.le_trans upper (Nat.le_of_eq eq))

end
end GSH.Mixed.Cold
