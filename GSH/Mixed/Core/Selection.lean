module

public import GSH.Mixed.Core.Band

@[expose] public section

/-!
The interval selections of §§24.3 and 26.3. The variable born is on
the doubled visit axis: 2*i for a start at visit i, 2*i+1 for a
start between i and i+1. One may include an extra initial visit for
a bare beginning and a final index for a seal. The successful
intervals are over a fixed given continuation. Failed launches and
unpaid installations are not included as winners.

An order with a future hit is held at the instant of inspection at
q when it started before q or is installed by the hit at q. A fresh
start at q is not yet held and so does not itself bar a checkpoint.
-/
set_option autoImplicit false

namespace GSH.Recall

inductive Kind where
  | high
  | low
  deriving DecidableEq, Repr

structure Award where
  born : Nat
  hit : Nat
  kind : Kind
  installed : Bool

def Award.held (a : Award) (q : Nat) : Prop :=
  q < a.hit ∧ (a.born < 2*q ∨ a.born = 2*q ∧ a.installed)

def Award.issued (a : Award) (q : Nat) : Prop := a.born = 2*q ∧ a.installed

/-- The field no_repeat is exactly the prohibition on H issuing H.
A V can be issued by either type and can itself issue H. -/
structure Intervals (lifetime : Nat) where
  wins : Award → Prop
  later : ∀ {a}, wins a → a.born < 2*a.hit
  duration : ∀ {a}, wins a → a.hit ≤ a.born/2 + lifetime
  disjoint : ∀ {a b}, wins a → wins b →
    a = b ∨ 2*a.hit ≤ b.born ∨ 2*b.hit ≤ a.born
  fromHit : ∀ {a q}, wins a → a.issued q → ∃ b, wins b ∧ b.hit = q
  no_repeat : ∀ {a b}, wins a → wins b → b.issued a.hit →
    a.kind = .high → b.kind = .low

namespace Intervals

variable {T : Nat} (W : Intervals T)

def paid (q : Nat) : Prop := ∃ a, W.wins a ∧ a.hit = q
def free (q : Nat) : Prop := ¬∃ a, W.wins a ∧ a.held q
def ready (q : Nat) : Prop :=
  W.free q ∨ ∃ a, W.wins a ∧ a.issued q ∧ a.kind = .low

theorem exclusive {q : Nat} {a b : Award}
    (wa : W.wins a) (wb : W.wins b) (ha : a.held q) (hb : b.held q) : a = b := by
  unfold Award.held at ha hb
  rcases W.disjoint wa wb with eq|l|r
  · exact eq
  · omega
  · omega

theorem on_hit {q : Nat} {a : Award}
    (wa : W.wins a) (hold : a.held q) (paid : W.paid q) : a.issued q := by
  obtain ⟨b,wb,pay⟩ := paid
  have old := W.later wb
  unfold Award.held at hold
  unfold Award.issued
  rcases W.disjoint wa wb with eq|l|r
  · subst a; omega
  · omega
  · rcases hold.2 with left|right
    · omega
    · exact right

theorem high_checkpoint {a : Award} (wa : W.wins a) (h : a.kind = .high) :
    W.ready a.hit := by
  by_cases busy : ∃ b, W.wins b ∧ b.held a.hit
  · obtain ⟨b,wb,hold⟩ := busy
    have issue := W.on_hit wb hold ⟨a,wa,rfl⟩
    exact Or.inr ⟨b,wb,issue,W.no_repeat wa wb issue h⟩
  · exact Or.inl busy

theorem pay_checkpoint {q : Nat} (paid : W.paid q) :
    ∃ t, q ≤ t ∧ t ≤ q+T ∧ W.ready t := by
  by_cases busy : ∃ a, W.wins a ∧ a.held q
  · obtain ⟨a,wa,hold⟩ := busy
    have issue := W.on_hit wa hold paid
    cases h : a.kind with
    | low => exact ⟨q,Nat.le_refl _,by omega,Or.inr ⟨a,wa,issue,h⟩⟩
    | high =>
      have st := issue.1
      have := W.duration wa
      have := hold.1
      exact ⟨a.hit,by omega,by omega,W.high_checkpoint wa h⟩
  · exact ⟨q,Nat.le_refl _,by omega,Or.inl busy⟩

/-- An endpoint of either admitted type within two maximal ordinary
durations. It can be strictly outside the original naming band. -/
theorem checkpoint (i : Nat) : ∃ q, i ≤ q ∧ q ≤ i+2*T ∧ W.ready q := by
  by_cases busy : ∃ a, W.wins a ∧ a.held i
  · obtain ⟨a,wa,hold⟩ := busy
    obtain ⟨t,lt,le,ok⟩ := W.pay_checkpoint ⟨a,wa,rfl⟩
    have := W.duration wa
    unfold Award.held at hold
    exact ⟨t,by omega,by omega,ok⟩
  · exact ⟨i,Nat.le_refl _,by omega,Or.inl busy⟩

def laterPay (r cap : Nat) : Prop :=
  ∃ i, r ≤ i ∧ i ≤ cap ∧ W.paid i

theorem lastPay {r cap : Nat} (existsPay : W.laterPay r cap) :
    ∃ i, r ≤ i ∧ i ≤ cap ∧ W.paid i ∧ ¬W.laterPay (i+1) cap := by
  by_cases later : W.laterPay (r+1) cap
  · obtain ⟨i,a,b,p,no⟩ := lastPay later
    exact ⟨i,by omega,b,p,no⟩
  · obtain ⟨i,lo,hi,p⟩ := existsPay
    have eq : i = r := by
      by_cases e : i=r
      · exact e
      · exact False.elim (later ⟨i,by omega,hi,p⟩)
    subst i
    exact ⟨r,lo,hi,p,later⟩
termination_by cap-r
decreasing_by
  obtain ⟨i,a,b,_⟩ := later
  omega

/-- When the band endpoint is not itself a visit, cap is the last
actual visit before it. Every later payment is beyond that endpoint.
The two fixed choices u,v are well inside the band. In the final
alternative the order already started before u, hence has an extra
v-u visits of age when it is transferred at v. -/
theorem low_choice {u v cap : Nat} (order : u < v) (inside : v ≤ cap) :
    (∃ q, u ≤ q ∧ q ≤ cap ∧ W.free q) ∨
    (∃ q a, u ≤ q ∧ q ≤ cap ∧ W.paid q ∧ W.wins a ∧ a.issued q ∧ cap < a.hit) ∨
    (∃ a, W.wins a ∧ a.born < 2*u ∧ a.held v ∧ cap < a.hit ∧ ¬W.laterPay u cap) := by
  by_cases paid : W.laterPay u cap
  · obtain ⟨q,uq,qc,hit,last⟩ := W.lastPay paid
    by_cases busy : ∃ a, W.wins a ∧ a.held q
    · obtain ⟨a,wa,hold⟩ := busy
      have after : cap < a.hit := by
        by_cases h : a.hit ≤ cap
        · exact False.elim (last ⟨a.hit,hold.1,h,⟨a,wa,rfl⟩⟩)
        · omega
      exact Or.inr (Or.inl ⟨q,a,uq,qc,hit,wa,W.on_hit wa hold hit,after⟩)
    · exact Or.inl ⟨q,uq,qc,busy⟩
  · by_cases busy : ∃ a, W.wins a ∧ a.held u
    · obtain ⟨a,wa,hold⟩ := busy
      have after : cap < a.hit := by
        by_cases h : a.hit ≤ cap
        · exact False.elim (paid ⟨_,Nat.le_of_lt hold.1,h,⟨a,wa,rfl⟩⟩)
        · omega
      have started : a.born < 2*u := by
        rcases hold.2 with h|h
        · exact h
        · exact False.elim (paid ⟨u,Nat.le_refl _,by omega,W.fromHit wa h⟩)
      exact Or.inr (Or.inr ⟨a,wa,started,⟨by omega,Or.inl (by omega)⟩,after,paid⟩)
    · exact Or.inl ⟨u,Nat.le_refl _,by omega,busy⟩

/-- Combine the high checkpoint selection with an actual finite
trajectory. No visit beyond the trajectory is used. -/
theorem high_choice {A : Line} (P : Path A) {i H w δ g : Nat}
    (costs : A.Measured δ g)
    (back : P.cost δ 0 + 110*(H*δ) ≤ P.cost δ i)
    (front : i+2*T ≤ P.last)
    (count : 100*(w+1) ≤ 10*H) :
    ∃ q k, i ≤ q ∧ q ≤ i+2*T ∧ q ≤ P.last ∧ W.ready q ∧
      k+w < q ∧ ∀ p, k ≤ p → p ≤ k+w → P.InBand δ H p q := by
  obtain ⟨q,a,b,ok⟩ := W.checkpoint i
  have endq := Nat.le_trans b front
  have wide := Nat.le_trans back (P.monotone δ a endq)
  obtain ⟨k,c,d⟩ := P.reverse costs endq wide count
  exact ⟨q,k,a,b,endq,ok,c,d⟩

end Intervals
end GSH.Recall
