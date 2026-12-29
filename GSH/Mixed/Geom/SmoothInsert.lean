module

public import GSH.Mixed.Geom.SmoothTrace

@[expose] public section

/-! Equality of inserted payment tags through every common
prefix, including coincident penultimate and last ranks. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Mixed.PacketSpec Journal
open scoped Classical
noncomputable section
variable {α M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}
    {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D}
    {w v : Journal α M D g.d}
    {i j k q r m : Nat}
    {P : Line} {p : Param} {n : Recent p}
    {x y z t a b c x' y' : Tape α M D g.d}

namespace SmoothSite
variable (h : SmoothSite F r (attach w (x++y)) (attach v (x'++y')) q)
include h

theorem initial_tags (lo : i≤q) : Paid w i ↔ Paid v i := by
  simpa only [attach,full] using h.tags i lo

theorem inserted (base : headAt w=headAt v) (len : headAt x=headAt x')
    (le : headAt w+headAt x≤q) (cut : Canonical x) (cut' : Canonical x')
    (n : Recent p) (lo : i≤q) :
    Paid (attach (F.rebuild w n x y) y) i ↔
      Paid (attach (F.rebuild v n x' y') y') i := by
  have tags := h.initial_tags lo
  by_cases yes : F.rewriteable w n x y
  · obtain ⟨a,b,c,eq,hit⟩ := yes
    obtain ⟨a',b',c',split,start,stop,claim⟩ := h.decode base len le cut' eq hit
    subst x;subst x'
    have endAt : headAt w+headAt (a++b++c)=headAt v+headAt (a'++b'++c') := by rw [base,len]
    rw [hit.positions,claim.positions,tags,start,stop,endAt]
  have no : ¬F.rewriteable v n x' y' :=
    fun e => yes (h.symm.possible base.symm len.symm (by omega) cut e)
  rw [attach,full,attach,full,F.rebuild_no yes,F.rebuild_no no,cut.end_tag,cut'.end_tag,
    tags,base,len]


end SmoothSite
end
end GSH.Mixed.Cold

