module

public import GSH.Mixed.Chart
public import GSH.Mixed.BookletShared

@[expose] public section

/-!
All required notices through a possible application.
The cut must be canonical, with a live site in the present
timeline. The application itself may be a shortened arrival.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Almanac
namespace Ledger
variable (E : Ledger F)

open Journal
variable {t x y z : Incidence.Program α M V D₀ b Aux g.d}


variable (h : CommonSite F (headAt w) (attach w (x++y)) (attach w (x++z))
       (headAt w+headAt x))
  (d₀ : Canonical x)
include h

theorem before_beat (lo : i≤x.length) :
    E.beat w (x++y) i=E.beat w (x++z) i := by
  have k := point_order w (x++y) lo
  rw [cut] at k
  rw [E.beat_ok h.first,E.beat_ok h.second,h.same_block k,point_common w lo y z]

include d₀

omit h d₀ in
theorem strict_point (k : Canonical x) (w : Journal α M (Record D₀ M V b Aux) g.d)
    (y : Incidence.Program α M V D₀ b Aux g.d) (lo : i<x.length) :
    point w (x++y) i<headAt w+headAt x := by
  rw [←cut w x y]
  exact point_strict w ((FirstGap.split _ _).mpr k) lo

theorem same_slot (lo : i<x.length) :
    (E.signal w (x++y) i).isSlot ↔ (E.signal w (x++z) i).isSlot := by
  have a := Nat.le_of_lt lo
  have k := E.agree_slots h (strict_point d₀ w y lo)
  rw [point_common w a y z] at k
  simp only [signal,FirstGap.crossing a y z,point_common w a y z]
  split
  · exact k
  exact Iff.rfl

theorem same_signal (lo : i<x.length)
    (old : E.beat w (x++y) i+E.times.delay ≤ E.beat w (x++y) x.length) :
    E.signal w (x++y) i=E.signal w (x++z) i ∧
      E.untilAt w (x++y) i=E.untilAt w (x++z) i ∧ E.untilAt w (x++y) i<x.length := by
  have a := Nat.le_of_lt lo
  simp only [signal,untilAt,FirstGap.crossing a y z]
  split
  · rw [E.beat_ok h.first,E.beat_ok h.first,cut] at old
    obtain ⟨e,j,l⟩ := E.agree_message h (bounds w _ _).1 old
    have k := l
    rw [j] at k
    have v := Nat.le_trans (bounds w (x++y) i).1 (E.range (bounds w _ _).2).1
    have b := local_lt (w:=w) ((FirstGap.split x y).mpr d₀) (by rw [cut];exact l) v
    have m := point_common w a z y
    rw [j,local_common w (Nat.le_of_lt k) y z] at b
    rw [m,e,j,local_common w (Nat.le_of_lt k) y z]
    exact ⟨rfl,rfl,b⟩
  exact ⟨rfl,rfl,lo⟩

theorem same_column (lo : i<x.length)
    (seen : (E.signal w (x++y) i).isSlot ∨ E.beat w (x++y) i<E.beat w (x++y) x.length) :
    (E.signal w (x++y) i).present=(E.signal w (x++z) i).present ∧
    (E.signal w (x++y) i).column=(E.signal w (x++z) i).column := by
  have a := Nat.le_of_lt lo
  simp only [signal,FirstGap.crossing a y z] at seen ⊢
  by_cases k : FirstGap (x++z) i
  · rw [ite_eq_left k,E.beat_ok h.first,E.beat_ok h.first,cut] at seen
    rw [ite_eq_left k,ite_eq_left k,point_common w a z y]
    exact E.agree_column h (bounds w _ _).1 (strict_point d₀ w y lo) seen
  simp only [k,ite_false,and_self]


theorem announcement {K Y : Type} (o : Message.Old p)
    (a c : Nat → Hot.Request K Y V) (b d : V) :
    (E.book w (x++y) o a b).Notice (E.book w (x++z) o c d) E.times x.length := by
  have beat := fun i (k : i≤x.length) => E.before_beat h k
  refine ⟨beat _ (Nat.le_refl _),?_,?_,?_⟩
  · intro i le
    cases i with
    | zero => exact ⟨beat 0 (Nat.zero_le _),Iff.rfl⟩
    | succ i => exact ⟨beat i (by omega),E.same_slot h d₀ (by omega)⟩
  · intro i le old
    cases i with
    | zero =>
      have e := beat 0 (Nat.zero_le _)
      simp only [Hot.Booklet.Agrees,Hot.Booklet.line,book,notice,Message.notice,e,
        Nat.zero_sub,iff_self,implies_true,and_self]
    | succ i =>
      obtain ⟨l,k,s⟩ := E.same_signal h d₀ (i:=i) (by omega)
        (old.resolve_left (Nat.succ_ne_zero i))
      have e := beat _ (Nat.le_of_lt s)
      rw [k] at e
      simp only [Hot.Booklet.Agrees,Hot.Booklet.line,book,notice,Message.notice,
        Nat.add_sub_cancel,e,l,k,iff_self,implies_true,and_self]
  · intro i le seen
    cases i with
    | zero =>
      have e := beat 0 (Nat.zero_le _)
      simp only [Hot.Booklet.ear,book,notice,Message.notice,Nat.zero_sub,e]
    | succ i =>
      obtain ⟨l,k⟩ := E.same_column h d₀ (i:=i) (by omega) seen
      have e := beat i (by omega)
      simp only [Hot.Booklet.ear,book,notice,Message.notice,Nat.add_sub_cancel,l,k,e]

end Ledger
end
end GSH.Mixed.Cold
