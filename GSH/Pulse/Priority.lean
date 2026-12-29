module

public import GSH.Pulse.Kit

@[expose] public section

/-!
Priority order in Sections 14.1, 17. A named prescription has to
win on the true reading. The earlier predicates are checked at the
true reading only. No agreement can assume that the failed
predicates will also fail on its other readings.
-/
set_option autoImplicit false
namespace GSH.Pulse
open GSH.High GSH.Scan GSH.Avoider GSH.Mix.Period
open scoped Classical
noncomputable section
variable {A M V C E H D : Type} {n k i j a m : Nat} {τ t x y o u r : Int}
  {F : High.Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}
  {T : Action A M V} {v : High.Vector M n} {z : Flags n}


structure Decision (C V H M : Type) (n : Nat) where
  marked : Option (Directed C V H)
  informed : Extra C V H M n
  terminal : Extra C V H M n
  angular : Rule C V H M n

namespace Decision
variable (d : Decision C V H M n)

def rule : Rule C V H M n :=
  fun v z => d.marked.or (arrange d.informed d.terminal d.angular v z)

def silent (q : Extra C V H M n) (v : High.Vector M n) (z : Flags n) :=
  ∀ r a, q=some (r,a) → ¬r.fire v z

theorem quiet {q : Extra C V H M n} (no : silent q v z) : extra q v z=none := by
  rcases q with _|⟨r,a⟩
  · rfl
  · exact ite_eq_right (no _ _ rfl)

theorem charged (a : d.marked=none) (s : Controlled d.angular (m*WideRows.limit m+1)) :
    Controlled d.rule (budget m) := by
  apply (arranged d.informed d.terminal s).refine
  intro _ _ h
  rw [rule,a,h];rfl

variable {p : Directed C V H} {q : Query M n}

theorem mark (a : d.marked=some p) : d.rule v z=some p := by rw [rule,a];rfl

theorem inform (a : d.marked=none)
    (yes : d.informed=some (q,p)) (hit : q.fire v z) : d.rule v z=some p := by
  rw [rule,a,arrange,prior,yes,extra,ask,ite_eq_left hit]
  rfl

theorem at_end (a : d.marked=none) (b : silent d.informed v z)
    (yes : d.terminal=some (q,p)) (hit : q.fire v z) : d.rule v z=some p := by
  rw [rule,a,arrange,prior,quiet b,prior,yes,extra,ask,ite_eq_left hit]
  rfl

theorem masked (a : d.marked=none) (b : silent d.informed v z)
    (c : silent d.terminal v z) : d.rule v z=d.angular v z := by
  simp only [rule,a,arrange,prior,quiet b,quiet c]
  rfl
end Decision

namespace Core
variable (K : Core T E D C n m τ k)
  (d : Decision C V H M n)
  {p : Directed C V H}

def triggered (f : Line A) (t : Int) (p : Directed C V H) :=
  d.rule (tape (block T f) (track K.Z f t) n)
    (flags K.J.toFrame t (track K.Z f t))=some p

theorem correct (h : K.triggered d f t p) :
    Sends T p.1 p.2 (K.out d.rule f t r).signal :=
  issue_direct K.B d.rule _ _ h

theorem crosses {j j' : K.J.Tag} (ne : j≠j')
    (west : K.left j x (cut f 0 x)) (east : K.right j' h y)
    (same : Same 0 (30*K.J.N) (shift f x) h)
    (near : Physical.Near K.J.N K.J.D x y t)
    (act : Physical.Info n E → Physical.Info n E → Directed C V H)
    (ang : d.angular=K.recorded act (K.J.read t))
    (clear : d.marked=none)
    (absent : ∀ e ∈ [d.informed,d.terminal],
      Decision.silent e (tape (block T f) (track K.Z f t) n)
        (flags K.J.toFrame t (track K.Z f t))) :
    K.triggered d f t (act (K.J.info j) (K.J.info j')) := by
  unfold triggered
  rw [d.masked clear (absent _ (by simp)) (absent _ (by simp)),ang]
  exact K.crossed act ne west east same near

theorem pay (assoc : ∀ i j k, T.mul (T.mul i j) k=T.mul i (T.mul j k))
    (h : K.triggered d f t p)
    (le : (K.J.lev n).M≤r) (e : r≤x) :
    T.plus (T.act p.1.x (block T f 0 x)) ((K.out d.rule f t r).beta T (block T f r x))=p.1.y :=
  payment K.B d.rule (spec K.Z f t) le e assoc (K.correct d (r:=r) h)

end Core
end
end GSH.Pulse
