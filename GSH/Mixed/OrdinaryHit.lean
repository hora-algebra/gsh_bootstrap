module

public import GSH.Mixed.SyntaxBorn

@[expose] public section

/-!
Every ordinary hit occurs at a canonical common location,
far enough past its opening to apply the disclosure calculation.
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

open Journal Almanac Hot
variable {K Y J : Type} {E : Ledger F}

namespace Edition
variable {u t x y z' : Incidence.Program α M V D₀ b Aux g.d}
    {l : Y} {d₀ : Bid p M V} {r₀ : Hot.Entry p.L K Y}
    {W : Edition E K Y J}


variable (h : W.Sound)
  (co : W.agenda.Common L u x y z' r₀)
  (g₀ : W.pointAt r₀.1 (x++y) i x.length)

structure Ordinary (W : Edition E K Y J)
    (l : Y) (x y : Incidence.Program α M V D₀ b Aux g.d)
    (i : Nat) (d : Bid p M V) : Prop where
  launch : W.launch l (x++y) i x.length d
  normal : d.plan.mode ≠ Pay.Mode.terminalV
  due : Due F (W.prior l) (x++y) W.delay i x.length

include co g₀ in
theorem ordinary : ∃ d, W.Ordinary r₀.1 x y i d := by
  obtain ⟨d,m,g⟩ := W.active g₀
  have n : d.plan.mode ≠ Pay.Mode.terminalV := fun e =>
    co.ordinary g₀ ((W.mode m).trans e)
  exact ⟨_,m,n,g.resolve_left n⟩

include h co g₀ in
theorem shared : Crossing F (W.prior r₀.1) x y z' := by
  obtain ⟨d,t⟩ := ordinary co g₀
  exact CommonSite.of_prefix h.final (here h co.left) (here h co.right)
    (t.launch.placed t.normal).2

namespace Ordinary
variable (l₀ : W.Ordinary l x y i d₀)
include l₀

theorem moved (h : W.Sound) (e : Crossing F (W.prior l) x y z') :
    W.Ordinary l x z' i d₀ :=
  ⟨l₀.launch.transfer l₀.normal (h.causal l) e l₀.due,l₀.normal,
    l₀.due.both e l₀.launch.bounds.1⟩

theorem terminal :
    (W.tag l (x++y) i).terminal=false := by
  rw [W.flag l₀.launch];exact decide_eq_false l₀.normal

theorem age : i=0 ∨
    (W.agenda.poll l (x++y)).clock i+E.times.near+E.times.delay≤
      (W.agenda.poll l (x++y)).clock (x.length+1) := by
  change _ ∨ E.beat (W.prior l) (x++y) (i-1)+_+_≤
    E.beat (W.prior l) (x++y) x.length
  rw [E.beat_ok l₀.launch.perm,E.beat_ok l₀.launch.perm,Nat.add_assoc]
  exact l₀.due

theorem mature : (W.agenda.poll l (x++y)).Mature E.times i x.length := by
  refine ⟨l₀.terminal,l₀.age,?_⟩
  intro k j le u
  have b : j≠0 := ((W.agenda.poll l (x++y)).visit.mp u).1
  change (W.tag l (x++y) i).general=false at k
  rw [W.general l₀.launch] at k
  obtain ⟨m,n,e⟩ := l₀.launch.counted l₀.normal k
  change E.beat (W.prior l) (x++y) (j-1) < E.beat (W.prior l) (x++y) x.length
  rw [E.beat_ok l₀.launch.perm,E.beat_ok l₀.launch.perm,cut]
  have l := Ledger.strict_point (l₀.launch.placed l₀.normal).1 (W.prior l) y
    (show j-1<x.length by omega)
  exact Line.before_visit _ e m l

end Ordinary
end Edition
end
end GSH.Mixed.Cold
