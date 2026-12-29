module

public import GSH.Mixed.Engine

@[expose] public section

/-!
A board may be evaluated on a single segment and then lifted to
the whole continuation. Caching, transactions and failed child
payments are unchanged by a substitution on the output.
-/
set_option autoImplicit false
namespace GSH.Pay
open scoped Classical
noncomputable section

variable {I K S U : Type}

def Answer.rename (f : S → U) : Answer K S → Answer K U
  | .stop s => .stop (f s)
  | .next s a => .next (f s) a

def Receipt.rename (f : S → U) (r : Receipt K S) : Receipt K U :=
  ⟨r.mode,r.order,r.cell,f ∘ r.give⟩

def Offer.rename (f : S → U) (e : Offer K S) : Offer K U :=
  ⟨e.command.rename f,e.span,e.newer⟩

def Board.rename (f : I → S → U) (B : Board I K S) : Board I K U :=
  ⟨B.E,B.keys,B.order,fun i => (B.action i).rename (f i),B.valid⟩

variable (L : Limits) (a : Tape K)

theorem Receipt.rename_install (r : Receipt K S) (f : S → U) :
    (r.rename f).install L a=r.install L a := rfl

theorem Receipt.rename_act (r : Receipt K S) (f : S → U) (n : Nat) :
    (r.rename f).act L n a=(r.act L n a).map (Answer.rename f) := by
  unfold act
  rw [r.rename_install]
  simp only [rename,Function.comp_apply]
  by_cases ready : Mode.ready L n a r.mode = true
  · by_cases terminal : r.mode = Mode.terminalV <;>
      simp only [ready, terminal, ite_true, ite_false] <;> rfl
  · simp only [ready, Bool.false_eq_true, ite_false, Option.map_none]

theorem Offer.rename_run (e : Offer K S) (f : S → U) :
    (e.rename f).run L a=(e.run L a).map (Answer.rename f) :=
  e.command.rename_act L (e.incoming L a) f _

def push (f : I → S → U) (v : I × Answer K S) :=
  (v.1,v.2.rename (f v.1))

theorem Board.rename_pending (B : Board I K S) (f : I → S → U) (l : List I) :
    first L a ((B.rename f).pending l)=(first L a (B.pending l)).map (push f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [pending,pending,show (B.rename f).E=B.E from rfl,
      show (B.rename f).valid=B.valid from rfl]
    by_cases h : B.E.Wins i ∧ B.valid i

    · rw [ite_eq_left h,ite_eq_left h,first,first,show (B.rename f).action i=(B.action i).rename (f i) from rfl,
        Offer.rename_run]
      cases (B.action i).run L a with
      | none => exact ih
      | some x => rfl
    · rw [ite_eq_right h,ite_eq_right h]
      exact ih

theorem Board.rename_first (B : Board I K S) (f : I → S → U) :
    first L a (B.rename f).queue=(first L a B.queue).map (push f) :=
  B.rename_pending L a f B.keys

theorem Board.earlier (B : Board I K S) (f : I → S → U)
    {i : I} {z : Answer K S} (e : first L a B.queue=some (i,z)) :
    first L a (B.rename f).queue=some (i,z.rename (f i)) := by
  rw [Board.rename_first,e]; rfl

theorem Board.recover (B : Board I K S) (f : I → S → U)
    {i : I} {z : Answer K U} (e : first L a (B.rename f).queue=some (i,z)) :
    ∃ y, first L a B.queue=some (i,y) ∧ y.rename (f i)=z := by
  rw [Board.rename_first] at e
  obtain ⟨⟨j,y⟩,eq,p⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨rfl,u⟩ := Prod.mk.inj p
  exact ⟨y,eq,u⟩

end
end GSH.Pay
