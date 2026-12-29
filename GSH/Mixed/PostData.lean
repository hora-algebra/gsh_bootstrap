module

public import GSH.Mixed.Additional

@[expose] public section

/-!
The immutable packet of a compulsory post includes the raw
coordinate of its neutral right boundary in the three table
moduli. Actual post positions do not enter the cache alphabet.
Explicit H residual data can occur as owners but cannot be
inserted into the post list by a fresh command.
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

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

abbrev Cached (p : Param) (M V : Type) := Position p × RightPacket p M V
abbrev Content (p : Param) (M V : Type) := Cached p M V ⊕ Explicit p M V

namespace Content

def target : Content p M V → Pay.Goal
  | .inl x => x.2.plan.goal
  | .inr x => x.target.goal

theorem listed (p : Param) (hm : Listed M) (hv : Listed V) : Listed (Content p M V) :=
  sum_listed ((position p).prod (rightPacket p hm hv)) (explicit p hm hv)

theorem address {x y δ : Int} (a : EqAt U δ x y) :
    Position.ofInt p x=Position.ofInt p (y-δ) := by
  apply Position.ext
  have b := Position.relative U.channel x 0
  rw [Int.sub_zero] at b
  exact b.trans (a.place.trans (Position.relative U.channel y δ).symm)

end Content

namespace PortRef
variable (c : PortRef α M V D₀ b Aux g.d)

def Writes := c.kind.right ∧ c.kind.hard=false

def cache : Cached p M V := (Position.ofInt p c.right,c.saved.right.packet)

theorem cache_norm : c.norm.cache=c.cache := by
  have e := Content.address c.norm_ok.right
  rw [Int.sub_zero] at e
  exact Prod.ext e.symm rfl

variable {c}
theorem Known.post (u : c.Known L t) (g₀ : WellFormed L t)
    (live : (F.line t).pick c.output<(F.line t).bound) :
    c.output<(F.line t).pick c.output ∧
    (F.line t).pick c.output≤c.output+2*s.δ ∧
    (c.Writes → (F.line t).post ((F.line t).pick c.output)) := by
  let A := F.actual t g₀
  obtain ⟨w,f,v,j,_,e,x⟩ := Spot.installed (A:=A) u
  have k := j.slot_before
  have b : (F.line t).pick c.output=min (Geom.post s w f v) (F.line t).bound := by
    rw [←e]
    exact j.first_complete (by omega) (by omega)
  have m : (F.line t).pick c.output=Geom.post s w f v := by omega
  have l := j.geometry
  rw [m]
  refine ⟨by omega,by omega,?_⟩
  intro h
  unfold Writes kind at h
  rw [←x] at h
  exact j.post_forced h.1 h.2

theorem Known.post_order (u : a.Known L t) (z : c.Known L t) (g₀ : WellFormed L t)
    (live : (F.line t).pick a.output<(F.line t).bound) (lt : a.output<c.output) :
    (F.line t).pick a.output<c.output := by
  have := u.post g₀ live
  have := u.apart z lt
  have := z.long
  have := F.space.long
  have := F.space.facts
  omega

theorem Known.same_post (u : a.Known L t) (z : c.Known L t) (g₀ : WellFormed L t)
    (live : (F.line t).pick a.output<(F.line t).bound)
    (same : (F.line t).pick a.output=(F.line t).pick c.output) : a=c := by
  have live' := same ▸ live
  rcases Nat.lt_trichotomy a.output c.output with l|e|l
  · have := u.post_order z g₀ live l
    have := z.post (F:=F) g₀ live'
    omega
  · exact u.same z F.length_pos e
  have := z.post_order (F:=F) u g₀ live' l
  have := u.post g₀ live
  omega

end PortRef
end
end GSH.Mixed.Cold
