module

public import GSH.Mixed.Geom.Tiles

@[expose] public section

/-! Causal windows before a pending gap. Equality of tape
prefixes suffices; no position or count in the two suffixes
needs to be postulated. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t u v w : Tape α M D d} {x b z i : Nat}

theorem delay_exact (u v : Tape α M D d) :
    delay (u++v) = delay u ∨ delay u = (letters u).length := by
  induction u with
  | nil => exact Or.inr rfl
  | cons a u ih =>
    cases a <;> simp only [List.cons_append,delay,letters,List.filterMap_cons,Symbol.literal,
      List.length_cons] at * <;> first | exact Or.inl trivial | omega

theorem delay_limit {i : Nat} (u v : Tape α M D d) (h : i ≤ (letters u).length) :
    min i (delay (u++v)) = min i (delay u) := by
  have := delay_exact u v
  have := delay_append u v
  omega

theorem base_earlier (T : Action α M V) (a : α) (v : Tape α M D d)
    (early : i < (letters u).length) :
    base T a (u++v) i = base T a u i := by
  rw [base,decorated_append,List.getElem?_append_left
    (by rw [decorated_length]; exact early)]
  rfl

theorem active_earlier (v : Tape α M D d) (early : i < (letters u).length) :
    Active (u++v) i ↔ Active u i := by
  constructor
  · rintro ⟨k,j,y,r,fin,use⟩
    rcases fin.split with ⟨r,h,_⟩|h
    · exact h.active use
    · have := h.bounds
      unfold width at this
      omega
  · rintro ⟨k,j,y,r,fin,use⟩
    exact (fin.append v).active use

theorem bridge_earlier (T : Action α M V) (a : α) (v : Tape α M D d)
    (early : i+10*d < (letters u).length) :
    bridge T a (u++v) i ↔ bridge T a u i := by
  rw [bridge,bridge,active_earlier v (by omega)]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,pos,small,h⟩
    exact ⟨p,pos,small,h.congr (fun _ _ hi => base_earlier _ _ _ (by omega))⟩
  · rintro ⟨p,pos,small,h⟩
    exact ⟨p,pos,small,h.congr (fun _ _ hi => (base_earlier _ _ _ (by omega)).symm)⟩

theorem signal_earlier (T : Action α M V) (a : α) (v : Tape α M D d)
    (early : i+10*d < (letters u).length) :
    signal T a (u++v) i = signal T a u i := by
  rw [signal,signal,bridge_earlier _ _ _ early,base_earlier _ _ _ (by omega)]

theorem port_earlier (P : Port (u++v) b) (w : Tape α M D d)
    (early : b+3*d < (letters u).length) :
    ∃ Q : Port (u++w) b, P.x=Q.x ∧ P.k=Q.k ∧ P.j=Q.j ∧ P.place=Q.place ∧
      (P.forced ↔ Q.forced) := by
  have l := P.lower
  rcases P.read.split with ⟨r,h,e⟩|h
  · let Q : Port (u++w) b := ⟨P.x,P.k,P.j,P.data,r++w,h.append w,P.active,P.lower,P.upper⟩
    refine ⟨Q,rfl,rfl,rfl,?_,Iff.rfl⟩
    have len := h.width_eq
    have := P.j.isLt
    unfold width at len
    have small : P.j.val ≤ (letters r).length := by omega
    change P.x + min P.j.val (delay P.rest) = P.x + min P.j.val (delay (r++w))
    rw [e,delay_limit _ _ small,delay_limit _ _ small]
  · have := h.bounds
    unfold width at this
    omega

theorem port_earlier_iff (v w : Tape α M D d) (early : b+3*d < (letters u).length) :
    Nonempty (Port (u++v) b) ↔ Nonempty (Port (u++w) b) :=
  ⟨fun ⟨p⟩ => ⟨(port_earlier p w early).choose⟩,
   fun ⟨p⟩ => ⟨(port_earlier p v early).choose⟩⟩

theorem forced_earlier_iff (v w : Tape α M D d) (early : b+3*d < (letters u).length) :
    (∃ P : Port (u++v) b, P.forced) ↔ ∃ Q : Port (u++w) b, Q.forced := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨q,_,_,_,_,same⟩ := port_earlier p w early
    exact ⟨q,same.mp h⟩
  · rintro ⟨p,h⟩
    obtain ⟨q,_,_,_,_,same⟩ := port_earlier p v early
    exact ⟨q,same.mp h⟩

end
end GSH.Mixed.Geom.Tape
