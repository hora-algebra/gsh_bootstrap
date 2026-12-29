module

public import GSH.Cinder.Isolate

@[expose] public section

/-!
At a hard left-only restart, the previous numerical account
has been settled. A fresh application is represented by one
left-only soft frame with zero claim and the same tail. No
length of a later low clock enters this description.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace Cinder

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

structure Slip (A M V : Type) (D : Beacon.Ports U n) (b d : Nat) (Aux : Type) where
  pattern : Motif A d
  trim : Fin (3*d+1)
  record : Record D M V b Aux

theorem patterns (a : Listed A) (d : Nat) : Listed (Motif A d) :=
  (Listed.fin (d+1)).prod (arrows (Listed.fin d) a)

namespace Slip

theorem listed (a : Listed A) (z : Listed (Record D M V b Aux)) :
    Listed (Slip A M V D b d Aux) := by
  apply Stages.listed_inj ((patterns a d).prod ((Listed.fin (3*d+1)).prod z))
    (fun i => (i.pattern,i.trim,i.record))
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩
  simp

variable (r : Slip A M V D b d Aux) (T : Action A M V) (L : Nat)

def saved := {r.record with left := {r.record.left with claim := T.zero}}

def frame : Frame A M (Record D M V b Aux) d :=
  ⟨r.pattern.1,r.pattern.2,⟨0,Nat.zero_lt_succ _⟩,r.trim,
   none,false,L+b+1,none,.softLeft,r.saved T⟩

def script := (r.frame T L).emit

def Proper :=
  0<r.pattern.1.val ∧
  (∃ f : High.Line A, Mix.Period.Least r.pattern.1.val f ∧
    ∀ i : Fin d, f i.val=r.pattern.2 i) ∧
  r.pattern.1.val∣r.trim.val

theorem admissible (ok : r.Proper) : (r.frame T L).Admissible L := by
  have low : L+b+1≤(L+b+1)*r.pattern.1.val := Nat.le_mul_of_pos_right _ ok.1
  exact ⟨ok.1,ok.2.1,Nat.dvd_zero _,ok.2.2,.inl rfl,
    fun _ => ⟨by change L≤(L+b+1)*r.pattern.1.val;omega,rfl,rfl,rfl⟩⟩

theorem legal (ok : r.Proper) :
    History L (r.script T L) ∧ Tape.pending (r.script T L)≤r.trim.val := by
  refine ⟨⟨Tape.WellFormed.emit (r.admissible T L ok),?_⟩,?_⟩
  · rw [script,Frame.seals_emit];rfl
  exact Tape.current [] (r.frame T L)

end Slip
end Cinder
end
end GSH.Fixture

