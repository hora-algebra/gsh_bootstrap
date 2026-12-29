module

public import GSH.Mixed.Geom.SmoothSite

@[expose] public section

/-!
A live site of one completion is also live on every other
completion with the same structural prefix. The only possible
shorter bound comes from a hard. Such a site would lie in the
long void after the hard stop and before the last output.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

namespace Almanac
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}


theorem smooth_site (F : Almanac T R s C L D) (wf : WellFormed L t) (wf' : WellFormed L u)
    (past : Smooth R.letter t u q) (a : (F.line t).site q) :
    (F.line u).site q :=
  Timeline.Smooth.current (A:=F.extended t wf) (B:=F.extended u wf')
    (P:=F.P) (o:=F.o t) (o':=F.o u) past
    (Nat.lt_succ_of_le past.lengths.1) (Nat.lt_succ_of_le past.lengths.2) rfl rfl a

theorem Final.smooth (hard : F.Final) (wf : WellFormed L t) (wf' : WellFormed L u)
    (past : Smooth R.letter t u q) (a : Alive (F.line t) q) :
    (F.line t).Exposed (F.line u) q := by
  have s := F.smooth_site wf wf' past a.2
  exact Timeline.Smooth.exposed (A:=F.actual t wf) (B:=F.actual u wf')
    (P:=F.P) (o:=F.o t) (o':=F.o u) past a.1
    (hard.available wf' past.lengths.2 s) rfl rfl a.2

end Almanac

theorem SmoothSite.of_agreement {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q r : Nat} {w v : Journal α M D g.d}
    (h : F.Final) (a : Almanac.permitted L w) (b : Almanac.permitted L v)
    (past : Smooth R.letter (Journal.erase w) (Journal.erase v) q)
    (same : ∀ i, i≤q → (Journal.Paid w i ↔ Journal.Paid v i))
    (live : Alive (F.changed w) q) (first : Pending w r) (second : Pending v r) :
    SmoothSite F r w v q :=
  ⟨a,b,past,same,live,(h.smooth a b past live).other,first,second⟩

end
end GSH.Mixed.Cold
