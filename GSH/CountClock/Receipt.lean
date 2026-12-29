module

public import GSH.CountClock.Known

@[expose] public section

/-!
The two opposite-age projections. These formulas have no
dependence on an unknown auxiliary tag. The right can
evaluate the short-age test on all matched pairs, even
when the physical count is in the exceptional mode.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}

open Mix.Residues

def detected (M : Machine p D U c) (w : M.Arm) (y : Int) :=
  M.mode w.tag≠.tiny ∧
  (80≤M.floor w.tag+w.nudge ∧ M.floor w.tag+w.nudge<160) ∧
  (w.face.shifted M.s%M.s.Q+M.s.Q/2)%M.s.Q=(-10*(y-10*M.s.C))%M.s.Q ∧
  0≤y ∧ y≤50*M.s.C ∧ y%p.bottom.T=(M.data w.tag).n₀%p.bottom.T ∧ y≤p.Y

namespace Pair
variable (r : M.Pair l w) (eq : n=l.face.sum M.s w.face z)
include r eq

theorem tc : n%p.bottom.T=(M.data w.tag).n₀%p.bottom.T :=
  (Int.emod_emod_of_dvd n (show p.bottom.T∣M.s.W from p.td)).symm.trans
    (congrArg (fun x => x%p.bottom.T) (r.bot eq))

theorem record : n%p.bottom.codeMod=(M.data w.tag).n₀%p.bottom.codeMod :=
  (Int.emod_emod_of_dvd n (show p.bottom.codeMod∣M.s.W from p.cd)).symm.trans
    (congrArg (fun x => x%p.bottom.codeMod) (r.bot eq))

theorem detects (y : Int) : p.bottom.opposite M.s n y ↔ M.detected w y := by
  by_cases e : M.mode w.tag=.tiny
  · have h := r.legal
    rw [e] at h
    have no := M.s.tiny_false h p.bottom.T z y
    rw [←eq] at no
    exact iff_of_false (fun t => no t.1) (fun t => t.1 e)
  have q := r.legal.exact z e
  rw [←eq] at q
  rw [Bottom.opposite,Scale.detects,detected,and_iff_right e,q,r.tc eq,
    ←and_assoc (a:=80*M.s.C≤M.s.weight n) (b:=M.s.weight n<160*M.s.C),
    Core.single_band,r.neutral eq]
  simp only [and_assoc]

theorem plain (tag : M.name w.tag=.inr h) (e : p.plain (p.tag h)=true) :
    M.table.read n=.blank := by
  have t := r.left.high h (by rw [r.same,tag])
  rw [r.same] at t
  have v := r.right.high h tag
  rw [e] at v
  rw [eq];exact r.legal.passive t v z M.table

theorem agrees (r' : M.Pair l' w) (eq' : m=l'.face.sum M.s w.face u) :
    M.table.read n=M.table.read m ∧ M.table.kind n=M.table.kind m ∧
    M.table.trim n=M.table.trim m ∧ n%p.W=m%p.W ∧
    (∀ y, p.bottom.opposite M.s n y ↔ p.bottom.opposite M.s m y) :=
  ⟨(r.answer eq).trans (r'.answer eq').symm,(r.kind eq).trans (r'.kind eq').symm,
    (r.shift eq).trans (r'.shift eq').symm,
    (r.bot eq).trans (r'.bot eq').symm,fun y =>
       (r.detects eq y).trans (r'.detects eq' y).symm⟩

end Pair

theorem Left.seed (l₀ : M.Left l) :
    l.face.age M.s%p.W=M.ξ l.tag%p.W := Core.Lbottom l.face l₀.amount

theorem Right.seed (r₀ : M.Right w) :
    w.face.age M.s%p.W=M.η w.tag%p.W := Core.Rbottom w.face r₀.amount

theorem Left.bottom (l₀ : M.Left l) (tag : M.name l.tag=.inl (d,e)) :
    l.face.age M.s%p.bottom.T=0 := (down l₀.seed p.td).trans (l₀.toClean.low tag).1
theorem Right.bottom (r₀ : M.Right w) (tag : M.name w.tag=.inl (d,e)) :
    w.face.age M.s%p.bottom.codeMod=0 ∧ w.face.age M.s%p.bottom.T=p.vcode e :=
  ⟨(down r₀.seed p.cd).trans (r₀.toClean.low tag).2.1,
    (down r₀.seed p.td).trans (r₀.toClean.low tag).2.2⟩

theorem Left.long (l₀ : M.Left l) (tag : M.name l.tag=.inr h) :
    p.bottom.long h (l.face.age M.s) :=
  (down l₀.seed p.cd).trans (l₀.toClean.shift tag).1.2.2.2.1

theorem Right.notSmall (r₀ : M.Right w) (tag : M.name w.tag=.inr h) :
    p.Y<w.face.age M.s%p.bottom.T := by
  rw [down r₀.seed p.td];exact (r₀.toClean.shift tag).2

end Machine
end
end GSH.CountClock

