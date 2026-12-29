module

public import GSH.Mixed.Booklet

@[expose] public section

/-!
The three tests of an individual application. The real checks
only use actually occupied positions. This remains true for an
omitted last high and for an unpaired low whose mate is still
unknown. No effective row is dropped just because its request
is ineligible or missing.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Booklet
open GSH.Pay GSH.Control GSH.Beacon PacketSpec
open scoped Classical
noncomputable section
variable {p : Param} {K U V : Type} {i j x : Nat}

variable (B : Booklet p K U V) (A : FrameTimes) (T : Beacon.Tables p)

theorem precise (i : Nat) :
    (B.episode A T).Timely i ↔
       (B.notice i).last≤(B.request i).pos ∧
       (B.request i).pos≤B.size ∧
       (B.kind i=.visit → B.clock i+A.mature ≤ B.clock ((B.request i).pos+1)) ∧
       ((B.request i).terminal → B.clock (B.size+1)≤B.clock i+A.terminal) := by
  have a : (B.episode A T).finish i < (B.episode A T).hits i ↔
      (B.notice i).last≤(B.request i).pos := before_apply
  have b : (B.episode A T).hits i ≤ (B.episode A T).stop ↔
      (B.request i).pos≤B.size := by
    change applyAt _ ≤ applyAt _ ↔ _
    unfold applyAt;omega
  constructor
  · rintro ⟨f,g,h,k⟩
    rw [B.start,B.hits] at h
    change _ → (B.episode A T).block (applyAt B.size)≤_ at k
    rw [B.application_block,B.start] at k
    exact ⟨a.mp f,b.mp g,h,k⟩
  · rintro ⟨f,g,h,k⟩
    refine ⟨a.mpr f,b.mpr g,?_,?_⟩
    · rw [B.start,B.hits];exact h
    · change _ → (B.episode A T).block (applyAt B.size)≤_
      rw [B.application_block,B.start];exact k

theorem range (h : (B.episode A T).Timely i) :
    i≤(B.request i).pos ∧ (B.request i).pos≤B.size := by
  obtain ⟨u,v,_⟩ := (B.precise A T _).mp h
  exact ⟨Nat.le_trans (B.forward _) u,v⟩

def Hidden (i j : Nat) :=
  ((B.kind i=.visit ∧ B.kind j=.slot) ∨ (B.kind i=.slot ∧ B.kind j=.visit)) ∧
    B.clock j≤B.clock (B.notice i).last+A.near

theorem hidden (h : (B.notice i).last<j) :
    (B.episode A T).near i j ↔ B.Hidden A i j := by
  rw [(B.episode A T).forward_near (issue_lt.mpr h),B.start,B.finish]
  rfl

def expires (i j : Nat) :=
  B.clock (B.notice i).last+(B.notice i).life<B.clock j

def sign (i j : Nat) := Beacon.Signed T (B.notice i).row (B.notice j).column

theorem value (a : (B.notice i).present) (b : (B.notice j).present) :
    (B.episode A T).predicts i j ↔ ¬ B.expires i j ∧ B.sign T i j := by
  change (_ ∧ (_ → _ ∧ _)) ↔ _
  unfold sign expires
  simp only [ear,line,a,b,true_and,true_implies,Nat.not_lt]

def exempt (i j : Nat) :=
  B.kind j=.visit ∧ ((B.request i).terminal ∨
    (B.request i).general ∧ B.clock ((B.request i).pos+1)=B.clock j)

theorem exemption : (B.episode A T).skip i j ↔ B.exempt i j := by
  unfold Episode.skip
  rw [B.hits,B.start];rfl

def WeakNear (i j : Nat) :=
  B.kind i=.visit ∧ B.kind j=.slot ∧
  B.clock j≤B.clock i+A.near ∧ B.clock i≤B.clock (B.notice j).last+A.near

theorem close : (B.episode A T).adjacent i j ↔ B.WeakNear A i j := by
  unfold Episode.adjacent
  rw [B.start,B.start,B.finish];rfl

def PastRefusal (i j : Nat) :=
  (B.notice j).last<i ∧ ¬B.Hidden A j i ∧ ¬B.expires j i ∧ B.sign T j i

def WeakRefusal (i j : Nat) := B.WeakNear A i j ∧ (B.notice j).weak

def FutureRefusal (i j : Nat) :=
  (B.notice i).last<j ∧ j≤(B.request i).pos ∧ ¬B.Hidden A i j ∧ ¬B.exempt i j ∧
    ¬(¬B.expires i j ∧ B.sign T i j)

def Reject (i j : Nat) := (B.notice j).present ∧
  (B.PastRefusal A T i j ∨ B.WeakRefusal A i j ∨ B.FutureRefusal A T i j)

theorem challenge (a : (B.notice i).present) :
    (B.episode A T).Challenge i j ↔ B.Reject A T i j := by
  have p : (B.episode A T).finish j < (B.episode A T).beginAt i ↔
      (B.notice j).last < i := issue_lt
  have q : (B.episode A T).finish i < (B.episode A T).beginAt j ↔
      (B.notice i).last < j := issue_lt
  have h : (B.episode A T).beginAt j < (B.episode A T).hits i ↔
      j ≤ (B.request i).pos := before_apply
  have opposite :
      ¬(B.episode A T).past i j ↔ (B.episode A T).predicts j i := 
    ⟨Classical.byContradiction,fun g h => h g⟩
  rw [Episode.Challenge,p,q,h,opposite,B.close,B.exemption]

  constructor
  · rintro (⟨l,b,c⟩|⟨l,b⟩|⟨l,e,k,d,m⟩)
    · have y : (B.notice j).present := c.1
      exact ⟨y,.inl ⟨l,mt (B.hidden A T l).mpr b,(B.value A T y a).mp c⟩⟩
    · exact ⟨B.nonempty _ (B.slot.mp l.2.1),.inr (.inl ⟨l,b⟩)⟩
    · have y : (B.notice j).present := by
        apply Classical.byContradiction
        intro bad
        exact m ⟨a,fun g => (bad g).elim⟩
      exact ⟨y,.inr (.inr ⟨l,e,mt (B.hidden A T l).mpr k,d,mt (B.value A T a y).mpr m⟩)⟩
  · rintro ⟨y,⟨l,b,c⟩|⟨l,b⟩|⟨l,e,k,d,m⟩⟩
    · exact .inl ⟨l,mt (B.hidden A T l).mp b,(B.value A T y a).mpr c⟩
    · exact .inr (.inl ⟨l,b⟩)
    · exact .inr (.inr ⟨l,e,mt (B.hidden A T l).mp k,d,mt (B.value A T a y).mp m⟩)

theorem earlier (h : (B.episode A T).Timely i)
    (r : B.Reject A T i j) : j≤(B.request i).pos := by
  rcases r.2 with ⟨e,_⟩|⟨⟨k,_,e,_⟩,_⟩|⟨_,e,_⟩
  · have := B.forward j
    have := B.range A T h
    omega

  · have g := ((B.precise A T i).mp h).2.2.1 k
    have := A.room
    exact Nat.le_of_not_gt (fun h => by
      have := B.ordered (show (B.request i).pos+1≤j from h)
      omega)
  · exact e

theorem one_check (a : (B.notice i).present)
    (h : (B.episode A T).Timely i) :
    (B.episode A T).Wins i ↔
      (B.kind i=.slot → (B.request i).terminal=false → (B.notice i).weak) ∧
      ¬∃ j, j≤(B.request i).pos ∧ B.Reject A T i j := by
  rw [Episode.outcome,Episode.Qualified,and_iff_right h]
  refine and_congr Iff.rfl (not_congr ?_)
  constructor
  · rintro ⟨j,k⟩
    have r := (B.challenge A T a).mp k
    exact ⟨j,B.earlier A T h r,r⟩
  · rintro ⟨j,_,r⟩;exact ⟨j,(B.challenge A T a).mpr r⟩

end
end GSH.Mixed.Hot.Booklet

