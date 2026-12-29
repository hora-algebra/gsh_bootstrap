module

public import GSH.Intervals.Piece

@[expose] public section

/-! The literal input is the last header before its output,
even if several delimiters occupy the same letter gap. -/
set_option autoImplicit false
namespace GSH.Intervals
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Avoider Recall
open scoped Classical
noncomputable section
variable {A M Y : Type} {d i j u v z n : Nat}
    {a b c t t' l r : Tape A M Y d}
variable {L : Nat} {B B' : Basis A M Y d} {f f' : Frame A M Y d}

def tail (f : Frame A M Y d) :=
  (if f.extra then [Symbol.mark] else []) ++ Frame.place f.initial ++
    Tape.plain f.writing ++ Frame.place f.terminal ++ [f.closing]

theorem shape (f : Frame A M Y d) : f.emit=f.opening::tail f := rfl

theorem no_other (f f' : Frame A M Y d) : f'.opening∉tail f := by
  unfold tail
  have e (m : Option M) : f'.opening∉(Frame.place m : Tape A M Y d) := by
    cases m <;> simp [Frame.opening,Frame.place]
  split <;> simp [Frame.opening,Frame.closing,Tape.plain] <;> exact ⟨e _,e _⟩

theorem first_only (eq : f.emit=a++f'.emit) : a=[] := by
  cases a with
  | nil => rfl
  | cons σ v =>
    rw [shape,shape,List.cons_append] at eq
    have x := (List.cons.inj eq).2
    exact (no_other f f' (x.symm ▸ List.mem_append_right v List.mem_cons_self)).elim

theorem recover (e : l++f.emit=r++f'.emit) :
    l=r ∧ f.q=f'.q ∧ f.startTrim=f'.startTrim := by
  have eq : l=r := by
    rcases List.append_eq_append_iff.mp e with ⟨w,rfl,h⟩|⟨w,rfl,h⟩ <;>
      rw [first_only h,List.append_nil]
  subst r
  have k := List.append_cancel_left e
  rw [shape,shape] at k
  obtain ⟨p,_,q⟩ := Symbol.input.inj (List.cons.inj k).1
  exact ⟨rfl,p,q⟩

end
end GSH.Intervals
