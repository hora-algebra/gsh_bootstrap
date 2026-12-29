module

public import GSH.Mixed.Prototype

@[expose] public section

/-!
One does not always restart at an ordinary episode boundary.
At a post-port installation, the new prefix can already have
waited part of the current episode. The saved trace on its
actual continuation has the previous entry and what is
already used. This is a semantic witness, not a new arm field.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A Q J V : Type}

abbrev Resume (A Q : Type) := Q × List A
def renew (r : Q) : Resume A Q := (r,[])

def Stroke.larger (e : Stroke Q J V) : Stroke (Resume A Q) J V :=
  ⟨e.fresh.map renew,e.fields,e.charge⟩

namespace Round
variable (D : Round A Q J V)

def restored : Round A (Resume A Q) J V :=
  ⟨renew D.start,fun i x y => (D.step i.1 (i.2++x) y).larger⟩

def seat (p y : List A) : Resume A Q :=
  ((D.scan p y).entry,(D.scan p y).used)

variable {D} {p x y : List A} {q : Resume A Q}

theorem seat_nil (D : Round A Q J V) (y : List A) :
    D.seat [] y=D.restored.start := rfl

theorem seat_stable (h : D.restored.Stable q x y)
    (origin : D.seat p (x++y)=q) :
    D.seat (p++x) y=(q.1,q.2++x) := by
  induction x using snoc generalizing y with
  | nil => simpa only [List.append_nil,List.nil_append] using! origin
  | append_singleton x a ih =>
    rw [List.append_assoc] at origin
    have eq := ih h.before origin
    have l := congrArg Prod.fst eq
    have r := congrArg Prod.snd eq
    change (D.scan (p++x) (a::y)).entry=q.1 at l
    change (D.scan (p++x) (a::y)).used=q.2++x at r
    have e : (D.step q.1 (q.2++(x++[a])) y).fresh=none := by
      have t := h.endHere (by simp)
      simpa only [restored,Stroke.larger,Option.map_eq_none_iff] using t
    rw [←List.append_assoc]
    simp only [seat,scan_one,tick,l,r,List.append_assoc q.2,e]

theorem seat_arrival {a : A}
    (h : D.restored.Stable q x (a::y))
    (origin : D.seat p ((x++[a])++y)=q) :
    (D.answer (p++(x++[a])) y).map (fun e => e.charge)=
      some (D.restored.step q (x++[a]) y).charge ∧
    ∀ u, (D.restored.step q (x++[a]) y).fresh=some u →
      D.seat (p++(x++[a])) y=u := by
  rw [List.append_assoc] at origin
  have eq := seat_stable h origin
  have l := congrArg Prod.fst eq
  have r := congrArg Prod.snd eq
  change (D.scan (p++x) (a::y)).entry=q.1 at l
  change (D.scan (p++x) (a::y)).used=q.2++x at r
  rw [←List.append_assoc]
  simp only [seat,restored,Stroke.larger,answer,scan_one,tick,l,r,List.append_assoc q.2]
  cases e : (D.step q.1 (q.2++(x++[a])) y).fresh <;> simp [renew]

end Round
end
end GSH.Mixed.Cold
