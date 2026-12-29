module

public import GSH.Mixed.Geom.SmoothAdmit
public import GSH.Mixed.NameRecovery

@[expose] public section

/-! A two-rank history is decoded at exactly the same times, even
if the chosen canonical factorizations are different. -/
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

omit h in
private theorem shorten {P Q : Line} (k : P.Exposed Q q) (le : i≤q) :
    P.Exposed Q i := by
  refine ⟨Nat.lt_of_le_of_lt le k.live,Nat.lt_of_le_of_lt le k.other,
    fun j b => k.same j (Nat.le_trans b le),fun j b => k.post j (Nat.le_trans b le),
    ?_,k.delay⟩
  intro j
  have := k.theta j
  unfold Seen at *
  omega

theorem decode (base : headAt w=headAt v) (len : headAt x=headAt x')
    (le : headAt w+headAt x≤q) (cut : Canonical x')
    (eq : x=a++b++c) (yes : Evidence F w n a b c y) :
    ∃ a' b' c', x'=a'++b'++c' ∧ headAt w+headAt a=headAt v+headAt a' ∧
      headAt w+headAt (a++b)=headAt v+headAt (a'++b') ∧ Evidence F v n a' b' c' y' := by
  subst x
  have tr := yes.2.2.2.2.transfer (shorten h.raw le)
  have hit : RankTrace (F.line (erase (attach v (x'++y')))) s.δ n (headAt v)
      (headAt w+headAt a) (headAt w+headAt (a++b)) (headAt v+headAt x') := by
    rwa [←base,←len]
  obtain ⟨a',b',c',split,start,stop,claim⟩ := hit.decode h.second cut
  exact ⟨a',b',c',split,start.symm,stop.symm,claim⟩

theorem possible (base : headAt w=headAt v) (len : headAt x=headAt x')
    (le : headAt w+headAt x≤q) (cut : Canonical x')
    (yes : F.rewriteable w n x y) : F.rewriteable v n x' y' := by
  obtain ⟨a,b,c,eq,d⟩ := yes
  obtain ⟨a',b',c',split,_,_,claim⟩ := h.decode base len le cut eq d
  exact ⟨a',b',c',split,claim⟩

end SmoothSite
end
end GSH.Mixed.Cold

