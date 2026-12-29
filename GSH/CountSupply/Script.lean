module

public import GSH.CountClock.Silent

@[expose] public section

/-!
All auxiliary fields can be assigned before selecting names.
This includes an arbitrary prescribed value of any further
finite type. The primary and the top cap are fixed as well.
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


def Prepared (M : Machine p D U c) (n : Int) (v : Name D E H) :=
  Compare.reserved (p.label v) (M.report n) ∧
  (p.stage v=0 → M.layout.free (M.layout.decode (M.core.limb n)) v)

def upper (M : Machine p D U c) (n : Int) := capped (max 0 (M.s.fold n/2))

theorem upper_ok (M : Machine p D U c) (n : Int) : Signed 100001 (M.upper n) := by
  unfold upper capped Signed;omega

structure Script (M : Machine p D U c) (n : Int) (v : Name D E H)
    (r : Ticket p D U) : Prop where
  ready : M.Prepared n v
  valid : r.ok v
  bottom : r.n₀=n%p.W
  caseMode : r.mode=M.s.mode n
  turn : r.far=Marks.farAt M.s.Z (M.s.fold n)
  cap : r.cap.val=M.upper n
  card : M.window.book.Selected (p.label v) (M.report n)
    (M.window.dec (M.s.comparison n)) r.card

theorem script (ready : M.Prepared n v₀) (h : p.demand v₀ (M.s.mode n) n ξ) (e₀ : U) :
    ∃ r, M.Script n v₀ r ∧ r.extras=e₀ ∧ r.first=ξ := by
  have f := h.1.1.digit
  have l : Signed p.W ξ := by have := f.1;have := f.2;unfold Signed;omega
  have m : Signed p.W (n%p.W) := by
    obtain ⟨a,b⟩ := Ordinary.rem p.wp n
    unfold Signed;omega
  obtain ⟨card,v⟩ := M.window.select (M.report n) (M.s.comparison n) (p.label v₀)
  let r : Ticket p D U :=
    ⟨e₀,⟨_,m⟩,⟨_,l⟩,⟨_,M.upper_ok n⟩,M.s.mode n,
     Marks.farAt M.s.Z (M.s.fold n),card⟩
  refine ⟨r,⟨ready,?_,Int.emod_emod _ _,rfl,rfl,rfl,v⟩,rfl,rfl⟩
  change p.demand v₀ (M.s.mode n) (n%p.W) ξ
  refine ⟨⟨⟨h.1.1.1,h.1.1.2⟩,?_⟩,h.2⟩
  simp only [Int.emod_emod]
  exact h.1.2

theorem lowPrepared (M : Machine p D U c) (n : Int) (d : D) (e : E) :
    M.Prepared n (.inl (d,e)) := by
  constructor
  · intro g k;cases k
  · intro _ t s q
    rw [M.kit.high] at q
    cases q

def guess (M : Machine p D U c) (n : Int) :=
  M.kit.p.guess (Stages.block (M.layout.decode (M.core.limb n)).main 0)

def occupied (M : Machine p D U c) (n : Int) : Option Group :=
  (M.guess n).map (fun t => (p.informed t).1)

theorem highPrepared (h : H) (quiet : Compare.exclude (M.report n)≠some (p.exposed h))
    (active : p.plain (p.tag h)=false →
      M.occupied n≠some (p.informed (p.tag h)).1) :
    M.Prepared n (.inr h) := by
  constructor
  · intro g k
    have v : p.exposed h=g := Option.some.inj k
    rwa [←v]
  · intro s u v q k same
    have a := (p.stageEq _).mp s
    apply active a
    rw [M.kit.high] at q
    have b : p.tag h=u := Option.some.inj q
    rw [M.kit.group] at same
    unfold occupied
    change M.guess n=some v at k
    rw [k,Option.map_some,b]
    exact congrArg some same.symm

end Machine
end
end GSH.CountClock

