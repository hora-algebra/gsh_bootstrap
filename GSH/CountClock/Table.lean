module

public import GSH.CountClock.Physical

@[expose] public section

/-! Reading the count table, with the top suppression and trim. -/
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

variable (M)

theorem decays (n : Int) : M.decision (n%M.s.period)=M.decision n := by
  unfold decision report
  rw [M.core.period,(M.s.decays n).2.2]

theorem read (n : Int) :
    M.table.read n=if Table.openAt (s:=M.s) n then M.decision n else Status.blank := by
  simp only [Table.read,table,M.decays]

theorem active (n : Int) (t : Kept M.s n a b) : M.table.read n=M.decision n := by
  rw [M.read,ite_eq_left ⟨t.lo,t.hi⟩]

theorem passive (n : Int) (t : M.decision n=.blank) : M.table.read n=.blank := by
  rw [M.read,t]
  split <;> rfl

theorem trim (n : Int) :
    M.table.trim n=((M.table.read n).right.map p.trim).getD 0 := by
  rw [M.read]
  simp only [Table.trim,table,Table.openAt,←M.s.stage_mod,M.decays]
  split <;> rfl

def ceiling (w : M.Arm) :=
  match M.name w.tag with
  | .inl _ =>
    if M.far w.tag then classifyTop M.s ((M.stamps.mu w.tag+w.face.top)%M.s.Z)
    else (true,false,capped ((M.data w.tag).cap.val+capped w.face.top))
  | .inr _ => classifyTop M.s (if M.mode w.tag=Mode.ordinary then w.face.top else M.s.Z-1)

def visible (w : M.Arm) := M.window.known (M.ticket w.tag) (M.claim w.tag) (M.mode w.tag)

def answer (w : M.Arm) :=
  if (M.ceiling w).1=true ∧ 90≤(M.ceiling w).2.2 then M.visible w else Status.blank

def output (w : M.Arm) := (M.answer w).kind (decide (200≤(M.ceiling w).2.2))

variable {M}
namespace Pair
variable (r : M.Pair l w) (eq : n=l.face.sum M.s w.face z)
include r eq

theorem stage : classifyTop M.s (M.s.stage n)=M.ceiling w := by
  have g := r.legal
  rw [eq,ceiling]
  cases v : M.name w.tag with
  | inl b =>
    obtain ⟨d,e⟩ := b
    rw [r.right.toClean.ordinary ⟨d,e,v⟩] at g
    have q := r.left.direct d e (by rw [r.same];exact v)
    rw [r.same] at q
    have p := r.right.direct d e v
    have u := r.left.upper d e (by rw [r.same];exact v)
    rw [r.same] at u
    cases k : M.far w.tag with
    | true =>
      rw [k] at q
      rw [g.far_top q]
      rfl
    | false =>
      rw [k] at q p
      rw [g.near_top q p,u k]
      rfl
  | inr h =>
    have q := r.left.high h (by rw [r.same];exact v)
    rw [r.same] at q
    rw [g.high_top q (r.right.high h v)]

theorem answer : M.table.read n=M.answer w := by
  rw [M.read,r.decision eq,Machine.answer,←r.stage eq]
  simp only [Table.openAt,classifyTop,classify,capped,decide_eq_true_eq]
  by_cases a : M.s.stage n≤M.s.Z-11 ∧ 90≤M.s.stage n
  · rw [ite_eq_left (And.symm a),ite_eq_left ⟨a.1,by omega⟩];rfl
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem kind : M.table.kind n=M.output w := by
  rw [Table.kind,r.answer eq,output,←r.stage eq]
  have e : (200≤M.s.stage n)=(200≤capped (M.s.stage n)) :=
    propext (by unfold capped; omega)
  simp only [classifyTop,classify]
  exact congrArg (M.answer w).kind (decide_eq_decide.mpr (Iff.of_eq e))

theorem shift : M.table.trim n=((M.answer w).right.map p.trim).getD 0 := by
  rw [M.trim,r.answer eq]
end Pair
end Machine
end
end GSH.CountClock

