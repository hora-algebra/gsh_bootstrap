module

public import GSH.Mixed.Common

@[expose] public section

/-!
Local comparisons before the winning application suffice to
fix its ordered numerical pulse and the origin of the next
episode, even when the shot is the last operation of a segment.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Round
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M V D I Q : Type} {d : Nat}
variable (A : Round (Symbol α M D d) Q I V) (T : Action α M V)

/-- All strict earlier answers are numerical identities and
continue the same episode. -/
def Earlier (q : Q) (x y : Tape α M D d) :=
  ∀ l r, x=l++r → l≠[] → r≠[] →
    (A.step q l (r++y)).fresh=none ∧ (A.step q l (r++y)).charge=T.zero

def Visible (q : Q) (x y : Tape α M D d) (v : V) :=
  (x=[] ∧ v=T.zero) ∨ (x≠[] ∧ A.Earlier T q x y ∧ (A.step q x y).charge=v)

variable {A T} {p x y : Tape α M D d} {q : Q}
variable {legal : Tape α M D d → Prop}

theorem Earlier.strict (early : A.Earlier T q x y)
    {a : Symbol α M D d} {t : Tape α M D d} (e : x=t++[a]) :
    A.Stable q t (a::y) := by
  intro l r eq small
  have stop : r++[a]≠[] := by simp
  rw [show a::y=[a]++y by rfl,←List.append_assoc]
  exact (early l (r++[a]) (by rw [e,eq,List.append_assoc]) small stop).1

theorem Earlier.finish (early : A.Earlier T q x y) (ne : x≠[]) (h : A.Opens p (x++y) q) :
    A.answer (p++x) y=some (A.step q x y) ∧
    ∀ r, (A.step q x y).fresh=some r → A.Opens (p++x) y r := by
  induction x using snoc with
  | nil => contradiction
  | append_singleton t a _ => exact judged (early.strict rfl) h

theorem Earlier.quiet (early : A.Earlier T q x y) (h : A.Opens p (x++y) q)
    (ok : legal (p++(x++y))) {t z : Tape α M D d}
    (eq : x=t++z) (positive : z≠[]) : Quiet (A.query legal) T p t := by
  intro l r e n
  have ee : x=l++(r++z) := by rw [eq,e,List.append_assoc]
  have nr : r++z≠[] := fun bad => positive (List.append_eq_nil_iff.mp bad).2
  have opened : A.Opens p (l++((r++z)++y)) q := by rw [←List.append_assoc l,←ee]; exact h
  have prior : A.Earlier T q l ((r++z)++y) := by
    intro b c split small _
    rw [←List.append_assoc c]
    exact early b (c++(r++z)) (by rw [ee,split,List.append_assoc]) small
      (fun bad => nr (List.append_eq_nil_iff.mp bad).2)
  have data := (prior.finish n opened).1
  have value := (early _ _ ee n nr).2
  have good : legal (p++l++((r++z)++y)) := by
    rw [List.append_assoc,←List.append_assoc l,←ee]
    exact ok
  exact ⟨(r++z)++y,by simp only [query,ite_eq_left good,data,Option.map_some,value]⟩

theorem Visible.pulse {v : V} (matchSite : A.Visible T q x y v)
    (h : A.Opens p (x++y) q) (ok : legal (p++(x++y))) :
    Pulse (A.query legal) T p x v := by
  rcases matchSite with z|⟨ne,early,charge⟩
  · exact .inl z
  have seen := (early.finish ne h).1
  have valid : legal ((p++x)++y) := by rw [List.append_assoc]; exact ok
  have result : (A.query legal).instant (p++x) y=some v := by
    simp only [query,ite_eq_left valid,seen,Option.map_some,charge]

  induction x using snoc with
  | nil => contradiction
  | append_singleton l a _ => exact .inr ⟨l,a,y,rfl,early.quiet h ok rfl (by simp),result⟩

theorem Visible.opened {v : V} (matchSite : A.Visible T q x y v)
    (ne : x≠[]) (h : A.Opens p (x++y) q) {r : Q}
    (land : (A.step q x y).fresh=some r) : A.Opens (p++x) y r := by
  rcases matchSite with ⟨eq,_⟩|⟨_,early,_⟩
  · contradiction
  exact (early.finish ne h).2 r land

end
end GSH.Mixed.Cold.Round
