module

public import GSH.Mixed.Rook
public import GSH.Mixed.Geom.Pending

@[expose] public section

/-!
The counter after the last delimiter and every bounded
truncation at the next one. A reset can carry a pending
assertion even when the next delimiter is coincident.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M D : Type} {d L : Nat}

namespace Observable

theorem pending : Observable (Tape.pending (α:=α) (M:=M) (D:=D) (d:=d)) := by
  let advance (u : Fin (3*d+1)) (s : Symbol α M D d) : Fin (3*d+1) :=
    ⟨Tape.advance u.val s, by cases s <;> simp only [Tape.advance] <;> (try split) <;> omega⟩
  have e (x : Tape α M D d) (n : Fin (3*d+1)) :
      (x.foldl advance n).val=x.foldl Tape.advance n.val := by
    induction x generalizing n with
    | nil => rfl
    | cons a x ih => exact ih (advance n a)
  have h := (foldl (Listed.fin _) (0 : Fin (3*d+1)) advance).map Fin.val
  change Observable (fun x : Tape α M D d => x.foldl Tape.advance 0)
  simpa only [e,Fin.val_zero] using h

theorem delay (k : Nat) :
    Observable (fun x : Tape α M D d => min k (Tape.delay x)) := by
  let step (a : Symbol α M D d) (r : Fin (k+1)) : Fin (k+1) :=
    match a with
    | .letter _ => ⟨min k (r.val+1),by omega⟩
    | .output .. => 0
    | _ => r
  have e (x : Tape α M D d) :
      (x.foldr step 0).val=min k (Tape.delay x) := by
    induction x with
    | nil => simp [Tape.delay]
    | cons a x ih =>
      cases a <;> simp only [step,Tape.delay,List.foldr_cons,Fin.val_zero] <;>
        dsimp only [step] at ih <;> omega

  simpa only [e] using (foldr (Listed.fin _) (0 : Fin (k+1)) step).map Fin.val

theorem prospect (s : GSH.Sites.Scale) (k : Nat) :
    Observable (Tape.prospect (α:=α) (M:=M) (D:=D) (d:=d) s k) :=
  (delay _).map (fun n => n+s.δ+3*s.R)

end Observable

def portAdmission (α M D : Type) (d L : Nat) : Admission α M D d :=
  ⟨fun i x => History L x ∧ Tape.pending x≤i.val,
   fun _ => ⟨History.nil _,Nat.zero_le _⟩⟩

theorem accepts_regular (ha : Listed α) (hm : Listed M) (hd : Listed D)
    (i : Fin (3*d+1)) :
    Observable ((portAdmission α M D d L).accepts i) :=
  ((syntax_regular ha hm hd L).two zero_seal And).two Observable.pending
    (fun ok n => ok ∧ n≤i.val)

theorem complete (p : Tape α M D d) (old : History L p) (f : Frame α M D d)
    (valid : f.Admissible L) (soft : f.kind.hard=false) :
    (portAdmission α M D d L).accepts f.endTrim (p++f.emit) :=
  ⟨old.next ⟨.emit valid,by simp [soft]⟩,Tape.current _ _⟩

end
end GSH.Mixed.Cold
