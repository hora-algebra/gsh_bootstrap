module

public import GSH.Mixed.Geom.Trace

@[expose] public section

/-! Literal gaps just before, between or after supports. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}


variable {l r : List (Run α)} {y : Run α → Prior → D}
namespace Control

theorem Valid.locate (h : K.Valid w p l) (early : p.out ≤ x) :
    ∃ r q, l=r++q ∧ (K.next w p r).out≤x ∧
      ∀ F q', q=F::q' → x<F.output K w (K.next w p r) := by
  induction h with
  | nil => exact ⟨[],[],rfl,early,by simp⟩
  | @cons p F l a b ih =>
    by_cases done : F.output K w p≤x
    · obtain ⟨r,q,rfl,e,f⟩ := ih done
      exact ⟨F::r,q,rfl,e,f⟩
    exact ⟨[],F::l,rfl,early,by simp [next];omega⟩

def inGap (R : Raw α g) (w : Word α) (p : Prior) (x : Nat) : List (Run α) → Prop
  | [] => x<w.length
  | F::_ => x<F.input R p

theorem Valid.gap_prefix (h : K.Valid w p l) (gap : inGap R w p x l) (early : p.out≤x)
    (T : Action α M V) (y : Run α → Prior → D) :
    ∃ v, Tape.letters (K.interval w T y p l w.length)=part w p.out (x+1) ++ v := by
  cases l with
  | nil =>
    change x<w.length at gap
    rw [interval,stream,next,List.nil_append,Tape.letters_plain,
      ←part_append w (Nat.le_succ_of_le early) gap]
    exact ⟨_,rfl⟩
  | cons F l =>
    change x<F.input R p at gap
    rw [interval_cons,Tape.letters_append,step_letters T y h.ready,
      ←part_append w (Nat.le_succ_of_le early) gap]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩

theorem Valid.gap_drift (h : K.Valid w p l) (gap : inGap R w p x l)
    (endAt : i≤x+1) :
    K.drift w i p l=0 := by
  cases l with
  | nil => rfl
  | cons F l =>
    change x<F.input R p at gap
    have := h.ready.early
    rw [drift,h.rest.drift_zero (by change i≤F.output K w p;omega)]
    omega

theorem plain_trace (text : t=K.project w T y) (split : K.runs w=l++r)
    (early : (K.next w .first l).out≤x) (gap : inGap R w (K.next w .first l) x r)
    (live : x<w.length) :
    K.coord w (x+1)=K.coord w x+1 ∧
    line R.letter (Tape.letters t) (K.coord w x) = line R.letter w x := by
  have valid := K.run_valid w
  rw [split] at valid
  have get (i : Nat) (lo : x≤i) (hi : i≤x+1) :
      K.coord w i + K.loss w .first l = i := by
    have d := K.coord_add w i
    rw [split,K.drift_append,valid.split.1.drift_loss (by omega),
      valid.split.2.gap_drift gap hi,Nat.add_zero] at d
    exact d
  have d0 := get x (by omega) (by omega)
  have d1 := get (x+1) (by omega) (by omega)
  have s := valid.split.1.stream_length T y
  simp only [Prior.first,Nat.zero_add] at s
  obtain ⟨v,eq⟩ := valid.split.2.gap_prefix gap early T y
  let u := Tape.letters (K.stream w T y .first l)
  let a := (K.next w .first l).out
  have len : u.length+K.loss w .first l=a := by
    change u.length+K.loss w .first l=a at s
    omega
  have read : Tape.letters t=u++part w a (x+1)++v := by
    rw [text,project,split,interval_append,Tape.letters_append,eq,List.append_assoc]
  change a≤x at early
  refine ⟨by omega,?_⟩
  have e : line R.letter (Tape.letters t) (K.coord w x) =
      line R.letter (part w a (x+1)) ((K.coord w x-u.length:Nat):Int) := by
    unfold line
    rw [read,Int.toNat_natCast,Int.toNat_natCast,List.getElem?_append_left (by
      rw [List.length_append,part_length w live];omega),List.getElem?_append_right (by omega)]
  rw [e,line_part R.letter w a (x+1) _ (by omega) (by omega)]
  unfold shift
  congr 1
  omega
end Control
end
end GSH.Mixed.Geom
