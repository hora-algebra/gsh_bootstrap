module

public import GSH.Mixed.Geom.MemoryHigh

@[expose] public section

/-! If a guarded completion preserves the low preview, the entire
ordered calculus through that output is identical, including both
the hard and the passive cases. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}

open GSH.Mix.Runs GSH.Recall GSH.Mixed.Cold
variable {u v u' v' : Tape α M D g.d} {cost center source : Nat}
  {W : Almanac T R s C L D}

namespace Panel

structure SamePrefix (U : Panel K w T t) (U' : Panel K w' T t') : Prop where
  run : U.run=U'.run
  prior : U.prior=U'.prior
  left : U.left=U'.left
  data : U.data=U'.data
  frame : U.frame=U'.frame
  after : U.run.after K w U.prior=U'.run.after K w' U'.prior

namespace SamePrefix
variable (h : SamePrefix U U')
include h

theorem start : U.start=U'.start := by rw [Panel.start,Panel.start,h.left]
theorem stop : U.stop=U'.stop := by rw [Panel.stop,Panel.stop,h.left,h.frame]
theorem date : U.date=U'.date := congrArg Prior.out h.after
theorem first : U.first=U'.first := by rw [Panel.first,Panel.first,h.run,h.prior]
theorem past : SamePast t t' U.stop :=
  ⟨U.left++U.frame.emit,U.rest,U'.rest,U.text,by rw [h.frame,h.left];exact U'.text,
    Nat.le_of_eq U.prefix_size.symm⟩

theorem output : t'=U.left++U.frame.emit++U'.rest := by rw [h.left,h.frame];exact U'.text

end SamePrefix

theorem SamePrefix.point {Aux : Type} {p : PacketSpec.Param} {E : Beacon.Tables p}
    {n : Nat} {D : Beacon.Ports E n} {b : Nat}
    {t t' : Tape α M (Incidence.Record D M V b Aux) g.d}
    {U : Panel K w T t} {U' : Panel K w' T t'} (h : SamePrefix U U') : U.ref=U'.ref := by
  unfold Panel.ref
  rw [h.frame,h.start,h.stop]

theorem Actual.again (old : U.Actual y)
    (part : Fragment R w w' 0 b) (values : SameValues K w y y' 0 b)
    (text : t'=K.project w' T y') (room : U.run.hi+g.base≤b) :
    ∃ U' : Panel K w' T t', U'.Actual y' ∧ SamePrefix U U' := by
  obtain ⟨l,r,lit⟩ := old
  have := K.look_size
  have := U.ok.inner
  have := U.ok.run.support.left
  have := g.thick
  have := g.positive
  have used : U.run.stop R+K.look≤b := by omega
  have start : U.run.lo+g.base≤b := by omega
  have yes := part.yes U.ok.run (.inl rfl) (by omega)
  obtain ⟨U',act,same⟩ := Panel.at_run text yes
  obtain ⟨l',r',next⟩ := act
  obtain ⟨_,pr,left,_⟩ := part.onset lit.split next.split (by rw [same]) start values T
  have eq : U.prior=U'.prior := lit.fromPrior.trans (pr.trans next.fromPrior.symm)
  have data : U.data=U'.data := by
    rw [lit.recorded,next.recorded,same,←eq]
    exact values _ _ U.ok ⟨.inl rfl,used⟩ (Nat.zero_le _)
  refine ⟨U',⟨l',r',next⟩,same.symm,eq,lit.preceding.trans (left.trans next.preceding.symm),
    data,?_,?_⟩
  · rw [Panel.frame,Panel.frame,same,←eq,←data]
    exact part.frame U.ok.run (.inl rfl) used _ _ _
  rw [same,←eq]
  exact part.after U.ok.run (.inl rfl) used _

end Panel
end
end GSH.Mixed.Geom
