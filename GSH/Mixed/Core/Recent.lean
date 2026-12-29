module

public import GSH.Mixed.Core.VisibleList
public import GSH.Mixed.Core.Opportunity

@[expose] public section

/-!
Recent factual histories under replacements. An invalid replacement
can be ignored even at a shortened arrival. This is independent of
the cache and does not require on-orbit payments to be well spaced.
-/
set_option autoImplicit false
namespace GSH.Recall.Path
variable {A : Line} {P : Path A} {j t x y w k : Nat}

def Short (P : Path A) (t i : Nat) : Prop :=
  ∃ y x, P.recent t (i+1)=some y ∧ P.recent t i=some x ∧ x < A.next y

/-- Older absent entries are allowed at initial ends. -/
structure Operative (P : Path A) (w t : Nat) : Prop where
  sites : ∀ i, i ≤ w → ∀ y, P.recent t i=some y → y < A.bound ∧ A.site y
  edge : ∀ i, i < w → ∀ y, P.recent t (i+1)=some y →
    ∃ x, P.recent t i=some x ∧ y < x ∧ x ≤ A.next y
  only : ∀ i j, i < j → j < w → P.Short t i → P.Short t j → False

def Shift (P : Path A) (w t : Nat) := ∀ i, i < w → P.recent (t+1) (i+1)=P.recent t i

theorem Shift.later (copy : P.Shift w t) (inside : j+1 < w)
    (short : P.Short (t+1) (j+1)) : P.Short t j := by
  obtain ⟨a,b,u,v,s⟩ := short
  exact ⟨a,b,(copy _ inside).symm.trans u,(copy _ (by omega)).symm.trans v,s⟩

theorem Shift.first (copy : P.Shift w t) (step : t < P.last)
    (room : 0<w) (short : P.Short (t+1) 0) : P.general (t+1) := by
  obtain ⟨a,b,u,v,s⟩ := short
  rw [copy _ room,P.newest _ (by omega)] at u
  rw [P.newest _ step] at v
  have hu := Option.some.inj u
  have hv := Option.some.inj v
  cases eq : P.general (t+1) with
  | true => rfl
  | false =>
    rw [←hu,←hv,P.complete t step eq] at s
    omega

theorem Operative.advance (old : P.Operative w t) (step : t < P.last)
    (copy : P.Shift w t)
    (secure : P.general (t+1) → ∀ i, i+1<w → ¬ P.Short t i) :
    P.Operative w (t+1) := by
  constructor
  · rintro (_|i) early y present
    · rw [P.newest _ step] at present
      rw [←Option.some.inj present]
      exact ⟨P.live _ step,P.atSite _ step⟩
    · rw [copy i (by omega)] at present
      exact old.sites _ (by omega) _ present
  · rintro (_|i) early y present
    · rw [copy 0 early,P.newest _ (by omega)] at present
      rw [←Option.some.inj present]
      exact ⟨_,P.newest _ step,P.growing _ step,P.upper _ step⟩
    · rw [copy (i+1) early] at present
      obtain ⟨x,earlier,ok⟩ := old.edge i (by omega) _ present
      exact ⟨x,(copy i (by omega)).trans earlier,ok⟩
  · intro i j lt room a b
    cases j with
    | zero => omega
    | succ j =>
      have prior := copy.later room b
      cases i with
      | zero => exact secure (copy.first step (by omega) a) _ room prior
      | succ i => exact old.only i j (by omega) (by omega) (copy.later (by omega) a) prior

theorem Span.noneEarlier {r : Nat} (old : P.Span r t) (enough : r+j+1 ≤ t) :
    ¬ P.Short t j := by
  rintro ⟨y,x,h,k,short⟩
  rw [old.recent (by omega)] at h k
  rw [←Option.some.inj h,←Option.some.inj k] at short
  have e := old.one (t:=t-(j+1)) (by omega) (by omega)
  rw [show t-(j+1)+1=t-j by omega] at e
  omega

/-- Capacity w counts preceding visits. At a general offer use
either a fully tested replacement or the actual shifted history. -/
structure Storage (P : Path A) (w : Nat) : Prop where
  initial : P.Operative w 0
  change : ∀ t, t < P.last → P.general (t+1) → P.Operative w (t+1) ∨ P.Shift w t

theorem Storage.closed (store : P.Storage w)
    (space : ∀ u v, 0 < u → u < v → v ≤ P.last →
      P.general u → P.general v → u+w ≤ v)
    (delay : ∀ u, 0 < u → u ≤ P.last → P.general u → w ≤ u)
    (now : t ≤ P.last) : P.Operative w t := by
  induction t with
  | zero => exact store.initial
  | succ t ih =>
    have old := ih (by omega)
    cases eq : P.general (t+1) with
    | false =>
      exact old.advance now (fun _ _ => P.older _ now eq _) (by rw [eq]; simp)
    | true =>
      rcases store.change _ now eq with ok|copy
      · exact ok
      apply old.advance now copy
      intro _ i lo
      have := delay (t+1) (by omega) now eq
      have valid : P.Span (t+1-w) t := by
        refine ⟨by omega,by omega,?_⟩
        intro v a b
        cases step : P.general v with
        | false => rfl
        | true =>
          have := space v (t+1) (by omega) (by omega) now step eq
          omega
      exact valid.noneEarlier (by omega)

open GSH.Control GSH.Opportunity

theorem Storage.protected {I : Type} {B : Book I} (store : P.Storage w)
    (headroom : w ≤ B.limit.K) (link : Linked B P 1 P.last)
    (now : t ≤ P.last) : P.Operative w t := by
  refine store.closed ?_ ?_ now
  · intro u v positive step live a b
    have := link.gap (i:=u) (j:=v) positive step (by omega) a b
    omega
  · intro u positive live a
    obtain ⟨e,v,r⟩ := link.paid u positive (by omega) a
    have := r.reserve
    have := r.refHit
    have := r.same
    omega

end GSH.Recall.Path
