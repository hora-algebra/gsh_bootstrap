module

public import GSH.Mixed.Platform
public import GSH.Mixed.SyntaxCheck

@[expose] public section

/-!
Unassigned single-segment histories. A strict earlier seal
cannot be hidden by a later zero-width symbol. Their regular
test is made on the entire ordered description.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M D P : Type} {d : Nat}

def One (t : Tape α M D d) :=
  ¬∃ x y, t=x++y ∧ Tape.seals x≠0 ∧ y≠[]

def Segment (L : Nat) (t : Tape α M D d) :=
  Tape.WellFormed L t ∧ One t

def History (L : Nat) (t : Tape α M D d) :=
  Tape.WellFormed L t ∧ Tape.seals t=0

theorem zero_seal : Observable (fun x : Tape α M D d => Tape.seals x=0) := by
  apply (Observable.empty_word.via Passes.assigned).iff
  intro x
  rw [←List.length_eq_zero_iff,Tape.assignment_len]

theorem one_regular : Observable (One (α:=α) (M:=M) (D:=D) (d:=d)) :=
  (((Bilateral.left zero_seal).two (Bilateral.right Observable.empty_word)
    (fun u v => ¬u ∧ ¬v)).gap).map Not

theorem segment_regular (ha : Listed α) (hm : Listed M) (hd : Listed D) (L : Nat) :
    Observable (Segment (α:=α) (M:=M) (D:=D) (d:=d) L) :=
  (syntax_regular ha hm hd L).two one_regular And

variable {L : Nat} {p t : Tape α M D d}

theorem alone : One t ↔ Tape.cutSeal t=(t,[]) := by
  constructor
  · intro ok
    have e := Tape.combined t
    have u : (Tape.cutSeal t).2=[] := by
      apply Classical.byContradiction
      intro ne
      apply ok
      refine ⟨_,_,e.symm,?_,ne⟩
      rcases Tape.through_or_clear t with h|h
      · rw [h.count]; decide
      · rw [Tape.noSeal h] at ne; contradiction

    refine Prod.ext ?_ u
    rw [u,List.append_nil] at e
    exact e
  · rintro ok ⟨x,y,rfl,pos,ne⟩
    have h := Tape.through (Nat.pos_of_ne_zero pos)
    have g := h.split ((Tape.cutSeal x).2 ++ y)
    rw [←List.append_assoc,Tape.combined,ok] at g
    exact ne (List.append_eq_nil_iff.mp (congrArg Prod.snd g).symm).2

theorem History.nil (L : Nat) : History (α:=α) (M:=M) (D:=D) (d:=d) L [] := ⟨.nil,rfl⟩

theorem History.extend (hp : History L p) (ht : Segment L t) : Segment L (p++t) :=
  ⟨hp.1.append ht.1,alone.mpr (by rw [Tape.clear hp.2,alone.mp ht.2])⟩

theorem History.next (hp : History L p) (ht : History L t) : History L (p++t) :=
  ⟨hp.1.append ht.1,by rw [Tape.seals_append,hp.2,ht.2]⟩

theorem front_segment (h : Tape.WellFormed L t) : Segment L (Tape.cutSeal t).1 := by
  refine ⟨h.split.1,alone.mpr ?_⟩
  rcases Tape.through_or_clear t with p|p
  · simpa only [List.append_nil] using p.split []
  · rw [Tape.noSeal p]; exact Tape.noSeal p

theorem Wire.front_segment {t : Wire α M D P d} (h : Tape.WellFormed L t) :
    Segment L (Wire.bare (Tape.cutSeal t).1) := by
  have e := Cold.front_segment (h.map Prod.fst)
  change Segment L (Tape.cutSeal (Wire.bare t)).1 at e
  rw [Wire.cut] at e
  exact e

end
end GSH.Mixed.Cold
