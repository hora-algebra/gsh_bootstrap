module

public import GSH.Mixed.Geom.EndAnswer
public import GSH.Mixed.Geom.Coordinates

@[expose] public section

/-!
A support and its actual emission, carrying both raw and
retained coordinates. Nominal aligned positions are extrapolated
across endpoint trims even if a neighboring deletion occurred.
-/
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

structure Panel (K : Control R) (w : Word α) (T : Action α M V)
    (t : Tape α M D g.d) where
  run : Run α
  prior : Prior
  data : D
  left : Tape α M D g.d
  rest : Tape α M D g.d
  ok : run.Ready K w prior
  text : t=left++(run.frame K w prior T data).emit++rest

namespace Panel
variable (B : Panel K w T t)

def frame := B.run.frame K w B.prior T B.data

def start := headAt B.left

def stop := endAt B.left B.frame

def nominalStart : Int := (B.start:Int)-B.frame.startTrim.val

def nominalStop : Nat := B.stop+B.frame.endTrim.val

def erased := (B.run.plan K w B.prior).del K

def date := B.run.output K w B.prior

def first := B.run.input R B.prior

def edge := B.run.eraseEnd K w B.prior

def last := lastGap R B.run B.stop B.frame.endTrim

theorem bits : B.frame.kind=K.kind (B.run.count R) ∧ B.frame.payload=B.data := ⟨rfl,rfl⟩

theorem ready : B.frame.Admissible (80*g.base) := B.ok.admissible

theorem aligned : B.run.Aligned R B.first ∧ B.run.Aligned R B.edge ∧ B.run.Aligned R B.date :=
  ⟨B.ok.input_aligned,B.ok.erase_aligned,B.ok.output_aligned⟩

theorem enter : B.first=B.run.start R+B.frame.startTrim.val := by
  rw [frame,B.ok.frame_trims.1]
  rfl

theorem leave : B.run.stop R=B.date+B.frame.endTrim.val := by
  rw [frame,B.ok.frame_trims.2]
  exact B.run.pos_diff R B.ok.good.v_bounds.2.2

theorem length : B.edge+B.frame.writing.length=B.date := by
  rw [frame,←B.ok.retained_part,part_length w B.ok.within]
  exact Nat.add_sub_of_le B.ok.early.2.2.1

theorem relation : B.stop+B.edge=B.start+B.date := by
  have := B.length
  change B.start+B.frame.writing.length+B.edge=_
  omega

theorem advance : B.edge=B.first+B.erased*B.run.q := B.ok.erase_length

theorem geometry :
    B.nominalStart ≤ B.start ∧
    B.start ≤ B.nominalStart+3*(g.d:Int) ∧
    B.stop ≤ B.nominalStop ∧ B.nominalStop ≤ B.stop+3*g.d ∧
    B.nominalStop ≤ B.last ∧ B.last < B.nominalStop+B.run.q := by
  have := B.frame.startTrim.isLt
  have := B.frame.endTrim.isLt
  have := B.ok.inner
  unfold nominalStart nominalStop last lastGap
  omega

theorem width :
    (B.nominalStop:Int)-B.nominalStart =
      ((B.run.count R:Int)-B.erased)*B.run.q := by
  have e : (B.run.stop R:Int)=(B.run.start R:Int)+(B.run.count R:Int)*B.run.q := by
    unfold Run.stop Run.pos; simp
  have u := B.advance
  have w' : (B.edge:Int)=(B.first:Int)+(B.erased:Int)*B.run.q := by
    rw [u,Int.natCast_add,Int.natCast_mul]
  have := B.enter
  have := B.leave
  have := B.relation
  unfold nominalStart nominalStop
  rw [Int.sub_mul]
  omega

theorem output : Finished t B.stop B.frame.kind B.frame.endTrim B.data B.rest :=
  finish_here B.text

theorem bounds : B.start≤B.stop ∧ B.stop≤headAt t := by
  have := B.output.bounds
  unfold Tape.width at this
  unfold start stop endAt headAt at *
  omega

theorem point : B.last+B.date=B.stop+B.run.hi := by
  have := B.leave
  have := B.ok.inner
  unfold last lastGap
  omega

theorem pending : Tape.pending (B.left++B.frame.emit) ≤ B.frame.endTrim.val := current _ _

theorem installed {A : Timeline T R s C L D} (e : t=A.text)
    (large : L≤80*g.base) (active : B.frame.kind≠.passive) :
    Installed A B.left B.frame B.rest :=
  ⟨e.symm.trans B.text,active,B.ready.shorter large⟩

end Panel
end
end GSH.Mixed.Geom
