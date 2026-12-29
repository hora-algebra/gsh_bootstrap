module

public import GSH.Mixed.Geom.Witness

@[expose] public section

/-! Every retained panel spells the true raw phased line.
The spelling result includes the first letter even if there is
a product mark, and purity holds strictly inside all panels. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
namespace Tape

theorem base_label (T : Action α M V) (a : α) (t : Tape α M D g.d) (i : Nat) :
    (base T a t i).1=line a (letters t) i := by
  unfold base line
  rw [←decorated_letters T t,Int.toNat_natCast,List.getElem?_map]
  cases (decorated T t)[i]? <;> rfl

theorem signal_label (T : Action α M V) (a : α) (t : Tape α M D g.d) (i : Nat) :
    (signal T a t i).1=line a (letters t) i := by
  unfold signal
  split <;> exact base_label _ _ _ _

theorem frame_plain {f : Frame α M D g.d} (e : t=u++f.emit++v)
    (T : Action α M V) (a : α) (lo : headAt u<i) (hi : i<endAt u f) :
    base T a t i=(line a f.writing ((i-headAt u:Nat):Int),none) := by
  have eq : (letters (u++f.before)).length=headAt u := by simp [headAt]
  rw [e,Frame.emit,Frame.interior,←List.append_assoc,←List.append_assoc,←List.append_assoc,
    List.append_assoc _ [f.closing],List.append_assoc _ (Frame.place _)]
  unfold endAt at hi
  rw [base_plain T a _ _ _ (by omega) (by omega),eq]

theorem frame_label {f : Frame α M D g.d} (e : t=u++f.emit++v)
    (a : α) (lo : headAt u≤i) (hi : i<endAt u f) :
    line a (letters t) i=line a f.writing ((i-headAt u:Nat):Int) := by
  unfold line
  rw [e,letters_append,letters_append,Frame.letters_emit,Int.toNat_natCast,Int.toNat_natCast,
    List.getElem?_append_left (by rw [List.length_append];exact hi),
    List.getElem?_append_right lo]
  rfl

end Tape

namespace Panel
variable (B : Panel K w T t)

def phase := shift B.run.f ((B.edge:Int)-B.start)

theorem least : Least B.run.q B.phase := shifted_least B.ok.run.support.primitive _

theorem spelling (lo : B.start≤i) (hi : i<B.stop) :
    line R.letter B.frame.writing ((i-B.start:Nat):Int) = B.phase i := by
  have := B.length
  have := B.aligned.2.1.bounds
  have := B.ok.run.offset
  have := B.ok.inner
  have := B.ok.early
  change i<B.start+B.frame.writing.length at hi
  have eq : B.frame.writing = part w B.edge B.date := B.ok.retained_part.symm
  rw [eq,line_part R.letter w B.edge B.date _ (by omega) (by omega)]
  have le : B.run.lo≤B.edge := by omega
  have bound : B.date≤B.run.hi := Nat.le_trans B.ok.early.2.2.2 B.ok.inner.1
  unfold phase shift
  rw [B.ok.run.support.letters _ (by omega) (by omega)]
  congr 1
  omega

theorem literal (lo : B.start≤i) (hi : i<B.stop) :
    line R.letter (letters t) i=B.phase i :=
  (frame_label (f:=B.frame) B.text R.letter lo hi).trans (B.spelling lo hi)

theorem plain (lo : B.start<i) (hi : i<B.stop) :
    base T R.letter t i=(B.phase i,none) := by
  rw [frame_plain (f:=B.frame) B.text T R.letter lo hi]
  exact congrArg (fun x => (x,none)) (B.spelling (Nat.le_of_lt lo) hi)

theorem pure (lo : B.start<i) (hi : i<B.stop) :
    Tape.observed T R t i=(B.phase i,none) :=
  (Tape.signal_ext (before_end (f:=B.frame) B.text lo hi)).trans (B.plain lo hi)

theorem natural :
    B.phase=shift B.run.f ((B.run.hi:Int)-B.last) := by
  have := B.relation
  have := B.point
  unfold phase
  congr 1
  omega

end Panel
end
end GSH.Mixed.Geom
