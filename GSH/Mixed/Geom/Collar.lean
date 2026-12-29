module

public import GSH.Mixed.Geom.Opposite

@[expose] public section

/-! Factor the projection at a raw gap before the next
input, retaining its actual prior for the first future
frame. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}


namespace Control

def collar (K : Control R) (w : Word α) (T : Action α M V)
    (y : Run α → Prior → D) (p : Prior) (x : Nat) : List (Run α) → Tape α M D g.d
  | [] => plain (part w x w.length)
  | F::r => plain (part w x (F.input R p)) ++ (F.frame K w p T (y F p)).emit ++
      K.interval w T y (F.after K w p) r w.length

theorem Valid.collar (h : K.Valid w p l) (early : p.out≤x) (gap : inGap R w p x l)
    (T : Action α M V) (y : Run α → Prior → D) :
    K.interval w T y p l w.length=plain (part w p.out x) ++ K.collar w T y p x l := by
  cases l with
  | nil =>
    change x<w.length at gap
    rw [interval,stream,next,List.nil_append,Control.collar,
      ←part_append w early (Nat.le_of_lt gap),plain_append]
  | cons F r =>
    change x<F.input R p at gap
    rw [interval_cons,step,Control.collar,←part_append w early (Nat.le_of_lt gap),plain_append,
      List.append_assoc,List.append_assoc,List.append_assoc]

theorem collar_split (text : t=K.project w T y) (split : K.runs w=l++r)
    (early : (K.next w .first l).out≤x) (gap : inGap R w (K.next w .first l) x r)
    (live : x≤w.length) :
    ∃ u, t=u++K.collar w T y (K.next w .first l) x r ∧ headAt u=K.coord w x := by
  have valid := K.run_valid w
  rw [split] at valid
  rw [text,project,split,interval_append,valid.split.2.collar early gap,
    ←List.append_assoc]
  refine ⟨_,rfl,?_⟩
  have len := valid.split.1.stream_length T y
  have e := K.coord_add w x
  rw [split,K.drift_append,valid.split.1.drift_loss early,
    valid.split.2.gap_drift gap (by omega),Nat.add_zero] at e
  rw [headAt,letters_append,List.length_append,letters_plain,part_length w live]
  simp only [Prior.first,Nat.zero_add] at *
  omega

end Control

theorem Batch.collar (h : Batch K w w' a b l r) (u : Slide R w w' a b)
    (values : Copies K w w' a b y y') (past : Relax g a b p p')
    (far : ∀ F∈l, a+inward g<F.lo)
    (valid : K.Valid w p l) (T : Action α M V) :
    K.collar w T y p (a+curb g) l=K.collar w' T y' p' (b+curb g) r := by
  cases h with
  | nil =>
    rw [Control.collar,Control.collar,u.raw (Nat.le_add_right _ _) u.first
      (show a+curb g+b=b+curb g+a by omega) u.extent]
  | @cons F G l r h k =>
    have op := h.late_input past (far _ List.mem_cons_self)
    have early : a≤F.input R p := by
      have := h.strict
      have := h.ok.offset
      exact Nat.le_trans (by omega) valid.ready.port_trims.1
    have late : a≤(F.after K w p).out := by
      change a≤F.output K w p
      have := valid.ready.early
      omega
    rw [Control.collar,Control.collar,h.frame op,values _ _ h p p',
      u.raw (Nat.le_add_right _ _) early (show a+curb g+b=b+curb g+a by omega) (h.input op),
      k.text u values (h.past op) valid.rest late]

end
end GSH.Mixed.Geom
