module

public import GSH.Mixed.Geom.SharedSuffix

@[expose] public section

/-!
A finite numerical state at an arbitrary ordered tape boundary.
It is exactly the remaining cap for the last active delimiter,
zero when its timer elapsed or a passive delimiter intervened.
The proof works also on arbitrary prefixes, before the next
truncation or a possible simultaneous further output is known.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
variable {α M D D' : Type} {d L a b x : Nat} {k : Kind} {j : Fin (3*d+1)}
  {t u v w r : Tape α M D d} {y : D}

def advance (n : Nat) : Symbol α M D d → Nat
  | .letter _ => n-1
  | .output j k _ => if k=.passive then 0 else j.val
  | _ => n

def pending (u : Tape α M D d) := u.foldl advance 0

theorem residual (n : Nat) (u v : Tape α M D d) :
    min n (delay (u++v)) ≤ headAt u + min (u.foldl advance n) (delay v) := by
  induction u generalizing n with
  | nil => simp [headAt,letters]
  | cons c u ih =>
    have h := ih (n-1)
    have e := ih n
    unfold headAt at *
    unfold letters at e h
    cases c <;> simp only [List.cons_append,delay,letters,List.filterMap_cons,Symbol.literal,
      List.length_cons,List.foldl_cons,advance] <;> omega

theorem pending_le (t : Tape α M D d) : pending t ≤ 3*d := by
  suffices h : ∀ n, n≤3*d → t.foldl advance n ≤ 3*d from h _ (Nat.zero_le _)
  induction t with
  | nil => exact fun _ e => e
  | cons c t ih =>
    intro n e
    apply ih
    cases c <;> simp only [advance] <;> (try split) <;> omega

theorem pending_map (f : D → D') (t : Tape α M D d) :
    pending (mapPayload f t) = pending t := by
  suffices h : ∀ n, (mapPayload f t).foldl advance n=t.foldl advance n from h 0
  induction t with
  | nil => intro; rfl
  | cons c t ih =>
    intro n
    cases c <;> apply ih

theorem pending_output (u : Tape α M D d) :
    pending (u++[.output j k y]) = if k=.passive then 0 else j.val := by
  rw [pending,List.foldl_append]
  rfl

theorem pending_frame (u : Tape α M D d) (f : Frame α M D d) :
    pending (u++f.emit) = if f.kind=.passive then 0 else f.endTrim.val := by
  rw [Frame.emit,←List.append_assoc]
  exact pending_output _

theorem current (u : Tape α M D d) (f : Frame α M D d) :
    pending (u++f.emit) ≤ f.endTrim.val := by
  rw [pending_frame]
  split <;> omega

theorem truncated (out : Finished u x k j y r) (active : k≠.passive)
    (limit : pending u≤b) (v : Tape α M D d) :
    locate x j (r++v) ≤ headAt u + min b (delay v) := by
  have len := out.width_eq
  have eq : pending u = r.foldl advance j.val := by
    obtain ⟨q,rfl,_⟩ := out
    rw [pending,List.foldl_append,List.foldl_cons,advance,ite_eq_right active]
  have := residual j.val r v
  unfold width at len
  unfold headAt at this
  unfold locate headAt
  omega

def prospect (s : GSH.Sites.Scale) (b : Nat) (v : Tape α M D d) :=
  min b (delay v) + s.δ+3*s.R

theorem inherited (out : Finished u x k j y r) (active : k≠.passive)
    (limit : pending u≤b) (v : Tape α M D d) (s : GSH.Sites.Scale) :
    GSH.Sites.place s (locate x j (r++v)) ≤ headAt u + prospect s b v := by
  have := truncated out active limit v
  unfold GSH.Sites.place prospect
  omega

end GSH.Mixed.Geom.Tape
