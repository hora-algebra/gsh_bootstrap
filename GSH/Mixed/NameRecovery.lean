module

public import GSH.Mixed.TaggedJourney
public import GSH.Mixed.Scope

@[expose] public section

/-!
Reading a rank certificate at a canonical payment cut writes
the exact operative path, including coincident terminal ranks.
-/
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
    {x y z t a b c : Tape α M D g.d}

theorem Canonical.bisect (h : Canonical x) (l : i≤headAt x) :
    ∃ a b, x=a++b ∧ Canonical a ∧ Canonical b ∧ headAt a=i := by
  refine ⟨x.take (index x i),x.drop (index x i),(List.take_append_drop ..).symm,
    gap.taken l,(gap.taken l).add.mp ?_,head_index_of_le l⟩
  rwa [List.take_append_drop]

theorem RankTrace.decode (h : RankTrace (F.line (erase (attach w (x++y))))
    s.δ n (headAt w) i j (headAt w+headAt x))
    (ok : Almanac.permitted L (attach w (x++y))) (cut : Canonical x) :
    ∃ a b c, x=a++b++c ∧ headAt w+headAt a=i ∧ headAt w+headAt (a++b)=j ∧
      Evidence F w n a b c y := by
  have hi := h.1
  have ij := h.2.1
  have jq := h.2.2.1
  obtain ⟨z,c,rfl,wz,wc,atj⟩ := cut.bisect (i:=j-headAt w) (by omega)
  obtain ⟨a,b,rfl,wa,wb,ati⟩ := wz.bisect (i:=i-headAt w) (by omega)
  have lo : headAt w+headAt a=i := by omega
  have mid : headAt w+headAt (a++b)=j := by omega
  exact ⟨_,_,_,rfl,lo,mid,wa,wb,wc,ok,by rw [lo,mid];exact h⟩
end
end GSH.Mixed.Cold

