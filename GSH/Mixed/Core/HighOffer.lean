module

public import GSH.Mixed.Core.PacketHistory
public import GSH.Mixed.Core.RankHistory

@[expose] public section

/-!
The two kinds of high receipt of §24.3, including a common target
for every eligible counting rank, and the reverse-band selection.
A bare end or hard must lie outside the supplied ordinary strip.
There is no fixed first rank before choosing the sender family.
-/
set_option autoImplicit false
namespace GSH.Pay.Reporting
open GSH.Recall GSH.Control GSH.Opportunity
variable {I α S J : Type} {C : Program I α S} {D : Nat} {H : Reporting C D}
  {L : Limits} {A : Line} {P : Path A} {n q p δ g w k : Nat}
  {entry : Nat → Option (Packet α)} {K : Tape α} {x : S}

def Offered (H : Reporting C D) (L : Limits) (P : Path A) (entry : Nat → Option (Packet α))
    (n : Nat) (x : S) (K : Tape α) (q : Nat) : Prop :=
  H.Free L n x K q ∨
    ∃ a j v r, a∈H.log L n x K ∧ a.issued q ∧ a.kind=.low ∧
      P.Witness L.R L.d j q ∧ entry (P.time j)=some v ∧ v.target.adjust L (q-j)=some r

theorem choose (trail : H.Follows L P entry n x K)
    (initial : Full P entry L.d (H.time x) K)
    (original : ∀ i packet, entry i=some packet → A.post i)
    (t : Nat) (start : 0<H.time x ∨ H.held x=none) (life : 0<D) (fromHere : H.time x<t) :
    ∃ q, t ≤ q ∧ q ≤ t+2*D ∧ H.Offered L P entry n x K q := by
  rcases start with warm|cold
  · exact checkpoint trail initial original t warm life fromHere
  have chain := H.chain L n x K
  rw [cold] at chain
  obtain ⟨u,lo,hi,ready⟩ := chain.from_empty.checkpoint t
  refine ⟨u,lo,hi,?_⟩
  rcases ready with free|⟨a,ok,issue,kind⟩
  · exact Or.inl free
  · obtain ⟨j,v,r,facts⟩ := recalled trail initial original ok issue kind (by omega)
    exact Or.inr ⟨a,j,v,r,ok,issue,kind,facts⟩

def GeneralTable (P : Path A) (L : Limits) (δ g p q a : Nat) : Prop :=
  ∃ table : Nat → Line.Name,
    (∀ i, (table i).count ≤ 30*L.H ∧ (table i).index ≤ (2001*δ)/g+2) ∧
    ∀ s, A.Visible δ a s →
      let i := A.slot δ a s
      1 ≤ i ∧ i ≤ (301*δ)/g+2 ∧
      (L.H+1)/2 ≤ (table i).count ∧ 1 ≤ (table i).index ∧
      A.Names δ s (P.time q) (table i) ∧ P.time p ≤ s

def OrbitTable (P : Path A) (L : Limits) (δ q a i : Nat) : Prop :=
  ∀ s (allowed : A.Visible δ a s),
    ∃ n k, ∃ live : A.chart.step s n<A.bound,
      0<k ∧ n=k+(q-i) ∧ (L.H+1)/2 ≤ n ∧ n ≤ 30*L.H ∧
      Path.Aligned P (Path.fresh A s n allowed.valid live) s i q k n ∧
      (Path.fresh A s n allowed.valid live).Witness L.R L.d k n ∧
      (∀ age, age ≤ L.R →
        P.recent q age=(Path.fresh A s n allowed.valid live).recent n age)

/-- Every initial reference within the promised cost has suitable
options. In the second branch the geometric witness is independent
of this reference. -/
def Ready (H : Reporting C D) (L : Limits) (P : Path A) (entry : Nat → Option (Packet α))
    (n : Nat) (x : S) (K : Tape α) (δ g p q : Nat) : Prop :=
  (H.Free L n x K q ∧
    ∀ a, P.time p ≤ a → A.clock δ a ≤ P.cost δ p+200*δ → GeneralTable P L δ g p q a) ∨
  ∃ a j v r, a∈H.log L n x K ∧ a.issued q ∧ a.kind=.low ∧ P.Witness L.R L.d j q ∧
    entry (P.time j)=some v ∧ v.target.adjust L (q-j)=some r ∧
    ∀ b, P.time p ≤ b → A.clock δ b ≤ P.cost δ p+200*δ → OrbitTable P L δ q b j

theorem Offered.tables (receipt : H.Offered L P entry n x K q)
    (m : A.Measured δ g) (large : L.d+100 ≤ L.H)
    (live : q≤P.last) (band : P.InBand δ L.H p q) :
    H.Ready L P entry n x K δ g p q := by
  rcases receipt with free|⟨a,j,v,r,present,issued,kind,access,packet,adjust⟩
  · refine Or.inl ⟨free,?_⟩
    intro a early first
    obtain ⟨table,fit,eligible⟩ := m.high_table (p:=P.time p) (H:=L.H)
      (by omega) early first (P.live _ live) (P.atSite _ live) band.1 band.2
    refine ⟨table,fit,?_⟩
    intro s allowed
    obtain ⟨l,r,c,rank,nam⟩ := eligible s allowed
    exact ⟨l,r,c,rank,nam,Nat.le_trans early allowed.after⟩
  · refine Or.inr ⟨a,j,v,r,present,issued,kind,access,packet,adjust,?_⟩
    intro b early small s allowed
    have hi := allowed.close
    exact Path.orbit_release m access large band (Nat.le_trans early allowed.after)
      allowed.valid (by omega)

theorem high_room (m : A.Measured δ g) (large : 10*L.d+100 ≤ L.H)
    (live : q ≤ P.last) (band : P.InBand δ L.H p q) :
    Room A δ L.R (P.time p) (P.time q) := by
  have := A.ending (δ:=δ) _ _ (m.front (P.time p))
  have size := Nat.mul_le_mul_right δ (show 10*L.R+100 ≤ L.H by have := L.window; omega)
  rw [Nat.add_mul,Nat.mul_assoc 10] at size
  have := m.pos
  have lo := band.1
  unfold Path.cost at lo
  refine ⟨P.live _ live,?_⟩
  unfold budget
  rw [Nat.add_mul]
  omega

variable {B : Book J} {bad : Nat → Prop}

/-- This quantifies only over the selected checkpoint or its
possible corridor, not over competing future trajectories. -/
structure Available (P : Path A) (L : Limits) (B : Book J)
    (δ k q : Nat) (bad : Nat → Prop) : Prop where
  guards : ∀ a n, a+n ≤ q →
      (∀ i, a ≤ i → i < a+n → P.InBand δ L.H i q) → Linked B P a n
  evidence : ∀ a n, a+n ≤ q → n ≤ width k →
      (∀ i, a ≤ i → i < a+n → P.InBand δ L.H i q) → Local P δ k a n bad

theorem pair (trail : H.Follows L P entry n x K)
    (initial : Full P entry L.d (H.time x) K)
    (original : ∀ i packet, entry i=some packet → A.post i)
    (start : 0<H.time x ∨ H.held x=none) (life : 0<D)
    (m : A.Measured δ g) (large : 10*L.d+100 ≤ L.H)
    (timing : width k ≤ B.limit.K) (long : 100*B.limit.K ≤ 10*L.H)
    {t : Nat} (after : H.time x<t) (front : t+2*D ≤ P.last)
    (back : P.cost δ 0+110*(L.H*δ) ≤ P.cost δ t)
    (ok : ∀ q, t≤q → q≤t+2*D → Available P L B δ k q bad) :
    ∃ q p, t≤q ∧ q≤t+2*D ∧ p<q ∧ P.InBand δ L.H p q ∧ ¬ B.Lost p ∧ ¬bad p ∧
      Room A δ L.R (P.time p) (P.time q) ∧ H.Ready L P entry n x K δ g p q := by
  obtain ⟨q,lo,hi,receipt⟩ := choose trail initial original t start life after
  have live : q≤P.last := by omega
  have safe := ok q lo hi
  have earlier := P.monotone δ lo live
  obtain ⟨p,before,band,a,b⟩ := exists_sender m live (by omega) timing long safe.guards safe.evidence
  exact ⟨q,p,lo,hi,before,band,a,b,high_room m large live band,
    receipt.tables m (by omega) live band⟩

end GSH.Pay.Reporting
