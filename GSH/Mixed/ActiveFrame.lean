module

public import GSH.Mixed.EarlyBound

@[expose] public section

/-!
Active support declarations retain the full pair of delimiters.
On these declarations the frame spells a literal power with no
interior observations, irrespective of arbitrary ordered steps in
front of its opening or just beyond its closing.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M D : Type} {d L : Nat}

structure ActiveFrame (L : Nat) (t u : Tape α M D d) (f : Frame α M D d)
    (v : Tape α M D d) : Prop where
  text : t=u++f.emit++v
  active : f.kind≠.passive
  valid : f.Admissible L

namespace ActiveFrame
variable {t u v x y : Tape α M D d} {f r : Frame α M D d}

theorem word (f : Frame α M D d) (v : Tape α M D d) (a : f.kind≠.passive)
    (h : f.Admissible L) :
    f.emit++v=f.opening::(Tape.plain f.writing++f.closing::v) := by
  rw [(h.pure a).2]
  simp

theorem full (h : ActiveFrame L t u f v) :
    t=u++f.opening::(Tape.plain f.writing++f.closing::v) := by
  rw [h.text,List.append_assoc,word _ _ h.active h.valid]

theorem length (h : ActiveFrame L t u f v) : headAt u+L≤endAt u f :=
  Nat.add_le_add_left (h.valid.pure h.active).1 _

theorem inside (h : ActiveFrame L t u f v) : endAt u f≤headAt t := by
  rw [h.text,head_advance,head_advance]
  have a : headAt f.emit=f.writing.length := by simp [headAt]
  unfold endAt
  omega

private theorem separate {a : Tape α M D d}
    (k : f.opening::(Tape.plain f.writing++f.closing::v)=
      a++r.opening::(Tape.plain r.writing++r.closing::y))

    (pos : a≠[]) (z : f.kind≠.passive) (valid : f.Admissible L) :
    ∃ b, a=f.emit++b ∧ v=b++r.opening::(Tape.plain r.writing++r.closing::y) := by
  cases a with
  | nil => contradiction
  | cons c l =>
    obtain ⟨m,n⟩ := List.cons.inj k
    subst c
    change Tape.plain f.writing++f.closing::v =
      l++r.opening::(Tape.plain r.writing++r.closing::y) at n
    rcases List.append_eq_append_iff.mp n with ⟨w,e,a⟩|⟨w,e,a⟩
    · cases w with
      | nil => simp [Frame.closing,Frame.opening] at a
      | cons u w =>
        have m := (List.cons.inj a).1
        subst u
        exact ⟨w,by rw [e,(valid.pure z).2];simp,(List.cons.inj a).2⟩
    cases w with
    | nil => simp [Frame.closing,Frame.opening] at a
    | cons c w =>
      have e' : r.opening=c := (List.cons.inj a).1
      have h : r.opening ∈ Tape.plain f.writing := by rw [e];simp [e']
      simp [Frame.opening,Tape.plain] at h

theorem later (h : ActiveFrame L t u f v) (k : ActiveFrame L t x r y)
    (lt : u.length<x.length) : ∃ b, x=u++f.emit++b ∧ v=b++r.emit++y := by
  have eq := h.full.symm.trans k.full
  rcases List.append_eq_append_iff.mp eq with ⟨a,e,g⟩|⟨a,e,g⟩
  · have n : a≠[] := by intro z;subst a;rw [e,List.append_nil] at lt;omega
    obtain ⟨b,v',w⟩ := separate g n h.active h.valid

    exact ⟨b,by rw [e,v',List.append_assoc],by rw [w,List.append_assoc,word _ _ k.active k.valid]⟩
  rw [e,List.length_append] at lt
  omega

theorem before (h : ActiveFrame L t u f v) (k : ActiveFrame L t x r y)
    (lt : u.length<x.length) : endAt u f≤headAt x := by
  obtain ⟨b,e,_⟩ := h.later k lt
  rw [e,head_advance,head_advance]
  have a : headAt f.emit=f.writing.length := by simp [headAt]
  unfold endAt
  omega

private theorem sameTail {w : Tape α M D d}
    (e : Tape.plain f.writing=Tape.plain r.writing++w)
    (q : r.closing::y=w++f.closing::v) :
    f.writing.length=r.writing.length ∧ f.closing=r.closing ∧ v=y := by
  cases w with
  | nil =>
    rw [List.append_nil] at e
    have l := congrArg List.length e
    exact ⟨by simpa [Tape.plain] using l,(List.cons.inj q).1.symm,(List.cons.inj q).2.symm⟩
  | cons h w =>
    have a : r.closing=h := (List.cons.inj q).1
    have m : r.closing∈Tape.plain f.writing := by rw [e];simp [a]
    simp [Frame.closing,Tape.plain] at m

private theorem same_frame (h : ActiveFrame L t u f v) (k : ActiveFrame L t x r y)
    (start : f.opening=r.opening) (last : f.closing=r.closing)
    (size : f.writing.length=r.writing.length) : f=r := by
  have left := (h.valid.active h.active).2
  have right := (k.valid.active k.active).2
  have first := Symbol.input.inj start
  have top := Symbol.output.inj last
  have count : f.copies=r.copies :=
    Nat.eq_of_mul_eq_mul_right h.valid.positive (by
      rw [Frame.writing_length,Frame.writing_length,←first.1] at size
      exact size)
  clear start last
  cases f;cases r
  simp only [Frame.mk.injEq]
  exact ⟨first.1,first.2.1,first.2.2,top.1,left.1.trans right.1.symm,
    left.2.1.trans right.2.1.symm,count,left.2.2.trans right.2.2.symm,top.2⟩

theorem same (h : ActiveFrame L t u f v) (k : ActiveFrame L t x r y)
    (eq : u.length=x.length) : u=x ∧ f=r ∧ v=y := by

  obtain ⟨a,b⟩ := List.append_inj (h.full.symm.trans k.full) eq
  obtain ⟨c,s⟩ := List.cons.inj b
  rcases List.append_eq_append_iff.mp s with ⟨w,l,m⟩|⟨w,l,m⟩
  · obtain ⟨i,j,o⟩ := sameTail l m
    exact ⟨a,same_frame h k c j.symm i.symm,o.symm⟩
  · obtain ⟨i,j,o⟩ := sameTail l m
    exact ⟨a,same_frame h k c j i,o⟩

theorem order (h : ActiveFrame L t u f v) (k : ActiveFrame L t x r y) :
    endAt u f≤headAt x ∨ (u=x ∧ f=r ∧ v=y) ∨ endAt x r≤headAt u := by
  rcases Nat.lt_trichotomy u.length x.length with lt|eq|gt
  · exact .inl (h.before k lt)
  · exact .inr (.inl (h.same k eq))
  · exact .inr (.inr (k.before h gt))

end ActiveFrame
end
end GSH.Mixed.Cold

