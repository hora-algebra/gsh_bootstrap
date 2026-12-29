module

public import GSH.Mixed.Pulse

@[expose] public section

/-!
One-segment comparison between the board engine and the finite
reader. A receipt for a successful terminal uses the same restart
as an otherwise unpaid seal. This lemma uses only ordered
symbol lengths, independent of the number of intervening letters.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J : Type} {d : Nat}
variable {q : Inquiry (Geom.Symbol α M D d) J V} {c : q.Reader}
variable {s : State α M D P U d} {a : GSH.Pay.Tape K} {i : I} {v : GSH.Pay.Answer K U}
variable (F : Rules α M D P U I K V d) (T : Action α M V) (H : Interface c P)

namespace Rules

def localChoice (s : State α M D P U d) (a : GSH.Pay.Tape K) :=
  first F.limits a (F.board s).queue

def frontCut (s : State α M D P U d) (i : I) :=
  s.unread.take ((F.page s).pos i)

def closeState (s : State α M D P U d) :=
  match s.front.getLast? with
  | some (.output i k u) => H.reset i k u.1 u.2
  | _ => c.C.start

def issue (s : State α M D P U d) (i : I) (v : GSH.Pay.Answer K U) :=
  (F.engine T).resume (v.rename (F.later s i))

theorem stopped (closed : 0<Geom.Tape.seals s.unread) (z : c.Display) :
    (H.walk T z s.front).1=closeState H s := by
  have h : Geom.Tape.Through s.front := Geom.Tape.through closed
  obtain ⟨p,n,k,u,e,g,b⟩ := h
  unfold closeState
  rw [e,H.sealed T z g b]
  simp

theorem local_valid (win : F.localChoice s a=some (i,v)) :
    (F.board s).valid i := ((F.board s).won win).2.1

theorem payment (win : F.localChoice s a=some (i,v)) :
    (F.engine T).turn ⟨s,a⟩=
      ⟨F.price T s i,some (F.issue T s i v)⟩ := by
  have e := (F.board s).earlier F.limits a (F.later s) win
  exact (F.engine T).wins (c:=⟨s,a⟩) e

theorem idle (lose : F.localChoice s a=none) :
    (F.engine T).turn ⟨s,a⟩=F.fallback T s := by
  apply (F.engine T).noPay
  rw [F.choice]
  exact congrArg (Option.map _) lose

theorem future (win : F.localChoice s a=some (i,v)) :
    F.frontCut s i++(F.issue T s i v).state.unread=s.unread := by
  have run := ((F.board s).won win).2.2
  have actual : (((F.engine T).board s).action i).run F.limits a =
      some (v.rename (F.later s i)) := by
    have e := ((F.board s).action i).rename_run F.limits a (F.later s i)
    rw [run] at e
    exact e
  rw [issue,F.outcome (F.local_valid win) a actual]
  exact List.take_append_drop _ _

theorem terminal (win : F.localChoice s a=some (i,v))
    (last : (F.page s).ends i) :
    0<Geom.Tape.seals s.unread ∧ F.frontCut s i=s.front ∧ F.issue T s i v=F.continuation s := by
  obtain ⟨e,yes⟩ := F.ends (F.local_valid win) last
  refine ⟨yes,?_,?_⟩
  · unfold frontCut
    rw [e]
    conv => lhs; rw [←s.combined,List.take_left]
  · have run := ((F.board s).won win).2.2
    have h : ((F.board s).action i).command.mode=Mode.terminalV := last
    unfold Offer.run Receipt.act at run
    split at run
    next =>
      cases run
      simp only [issue,GSH.Pay.Answer.rename,later,ite_eq_left last]
      rfl
    next => contradiction

theorem inside (win : F.localChoice s a=some (i,v)) :
    F.frontCut s i=s.front.take ((F.page s).pos i) := by
  unfold frontCut
  have := (F.pos (F.local_valid win)).2
  exact (by conv => lhs; rw [←s.combined,List.take_append_of_le_length this])

theorem ordinary (win : F.localChoice s a=some (i,v))
    (notLast : ¬(F.page s).ends i) : Geom.Tape.seals (F.frontCut s i)=0 := by
  have e := (F.local_valid win).2.2.2
  rw [ite_eq_right notLast] at e
  rw [F.inside win,←Wire.bare_seals]
  simpa only [Wire.bare,Geom.Tape.mapPayload,List.map_take] using e

end Rules
end
end GSH.Mixed.Hot
