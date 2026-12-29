module

public import GSH.Mixed.Warm
public import GSH.Activity.Pilots

@[expose] public section

/-!
The pilot judge depends on the recent visit window, not on
earlier paid tags. An apparent predecessor with a long literal
flight still costs at most 100δ.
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
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


namespace Warm
variable (h : Warm E q w v)
include h

theorem prior (start : q≤i) (near : m≤E.radius) :
    F.Prior m w i j ↔ F.Prior m v i j := by
  constructor
  · rintro ⟨x,u,d⟩
    exact ⟨x,(h.near_visit start near d).mp u,(h.spent start near).mp d⟩
  rintro ⟨x,u,d⟩
  exact ⟨x,(h.symm.near_visit start near d).mp u,(h.spent start near).mpr d⟩

theorem arrives (ok : Almanac.permitted L w) (start : q≤i)
    (l : F.RegularArrival w i) : F.RegularArrival v i := by
  refine ⟨(h.attend start).mp l.1,?_⟩
  rw [←h.text]
  rcases l.2 with a|⟨j,early,ear,e⟩
  · exact .inl a
  obtain ⟨r,link,_,d⟩ := h.link
  refine .inr ⟨j,early,(link.attend ?_).mp ear,e⟩
  apply Nat.le_of_not_gt
  intro bad
  have b := (d.resolve_left (by omega)).2
  have c := (F.changed w).ordered s.δ start
  have d₀ := (F.changed w).ordered s.δ (Nat.le_of_lt bad)

  have d₁ := (F.measured _ ok).cost_high (p:=j) ear.1
  rw [e] at d₁
  have := (F.measured _ ok).pos
  simp only [Almanac.changed,Journal.cost] at b c d₀
  omega

theorem prev (ok : Almanac.permitted L w) (visit : q=0 ∨ Attend (F.changed w) q)
    (start : q≤i) (l : F.Prev w i j) : F.Prev v i j := by
  obtain ⟨u,x,k⟩ := l
  have le : q≤j := by
    apply Nat.le_of_not_gt
    intro bad
    have := Archive.before_visit (visit.resolve_left (by omega)) bad
    have : block (F.changed w) q≤block (F.changed w) i := (F.changed w).label_mono start
    omega
  exact ⟨u,h.arrives ok le x,by have := h.offset start le;omega⟩

theorem later (start : q≤i) :
    F.Later m w i j ↔ F.Later m v i j := by
  by_cases ij : i<j
  · have e := Nat.le_of_lt (Nat.lt_of_le_of_lt start ij)
    rw [Almanac.Later,Almanac.Later,h.attend e]
    have := h.offset start e
    exact and_congr Iff.rfl (and_congr Iff.rfl (by omega))
  simp [Almanac.Later,ij]

theorem ambient (start : q≤i) :
    F.Ambient m w i j ↔ F.Ambient m v i j := by
  apply exists_congr
  intro l
  rw [h.later start]

  by_cases lt : i<l
  · obtain ⟨_,c,b⟩ := h.shared
    have a := Nat.le_trans b (Nat.le_trans start (Nat.le_of_lt lt))
    rw [Almanac.Guarded,Almanac.Guarded,c.site,c.common.successor a]
  simp [Almanac.Later,lt]

theorem valid : Almanac.permitted L w ↔ Almanac.permitted L v := by
  unfold Almanac.permitted;rw [h.text]

theorem begins (visit : q=0 ∨ Attend (F.changed w) q) :
    q=0 ∨ Attend (F.changed v) q := visit.imp id ((h.attend (Nat.le_refl _)).mp)

theorem opens (ok : Almanac.permitted L w)
    (visit : q=0 ∨ Attend (F.changed w) q) (start : q≤a.output)
    (near : m≤E.radius) (o : F.OpenOK m w a) : F.OpenOK m v a := by
  have west (u : D₀.W.Raw) : F.UsesWest m a.origin u w a.output →
      F.UsesWest m a.origin u v a.output :=
    fun f j p => f j ((h.prior start near).mpr p)
  refine ⟨h.valid.mp ok,?_⟩
  have v₀ := o.2
  cases e : a.west with
  | some y => rw [e] at v₀;exact west y v₀
  | none =>
    rw [e] at v₀
    obtain ⟨l,t,⟨j,p,r⟩,s⟩ := v₀
    exact ⟨l,t,⟨j,h.prev ok visit start p,r⟩,west _ s⟩

end Warm
end
end GSH.Mixed.Cold
