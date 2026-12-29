module

public import GSH.Mixed.Core.Orders

@[expose] public section

/-!
Prefix causality of the activation comparisons, Sections 21.5, 22.3–4
and 27.4. The two episodes can have unrelated futures after the site
t, and can resolve pending mate questions differently. The prefix
hypotheses describe which individual readings are already available.
They do not require equality of complete records or their future
permissions. A persistent older table may be supplied as unconditional
comparison readings. All low openings, including a still unsettled U,
are columns.
-/
set_option autoImplicit false
namespace GSH.Control.Episode
variable {I : Type} (E : Episode I)

def loaded (t lag : Nat) (i : I) : Prop :=
  E.role i = .old ∨ E.start i+lag ≤ E.block t

def matureBy (t lag : Nat) (i : I) : Prop :=
  E.role i = .old ∨ E.start i + E.K + lag ≤ E.block t

def visible (t : Nat) (j : I) : Prop :=
  E.role j = .slot ∨ E.start j < E.block t

/-- The later item's finish is deliberately absent. A proposed U
whose eventual mate is unknown at the target is still a column. -/
theorem forward_near {i j : I} (order : E.finish i < E.beginAt j) :
    E.near i j ↔
    ((E.role i = .visit ∧ E.role j = .slot) ∨
     (E.role i = .slot ∧ E.role j = .visit)) ∧
     E.start j ≤ E.last i + E.K := by
  have le : E.start i ≤ E.last i := E.monotone (E.ordered i)
  have forward : E.last i ≤ E.start j := E.monotone (Nat.le_of_lt order)
  have le' : E.start j ≤ E.last j := E.monotone (E.ordered j)
  constructor
  · rintro (⟨a,b,p,_⟩|⟨a,b,_,p⟩)
    · exact ⟨Or.inl ⟨a,b⟩,by omega⟩
    · exact ⟨Or.inr ⟨b,a⟩,p⟩
  · rintro (⟨h|h,u⟩)
    · have point : E.last i = E.start i :=
        congrArg E.block (E.point i (by rw [h.1]; decide))
      exact Or.inl ⟨h.1,h.2,by omega,by omega⟩
    · exact Or.inr ⟨h.2,h.1,by omega,u⟩

/-- t is a true possible arrival, lag is a uniform upper bound on
mate, first-rank, weak and pilot resolution in *completed blocks*.
Do not assume the opening row, its finish or its weak comparison is
already settled for an item in the last lag blocks. -/
structure Disclosed (F : Episode I) (t lag : Nat) : Prop where
  positive : 0 < lag
  scale : E.K = F.K
  current : E.block t = F.block t
  openKey : ∀ j, E.beginAt j < t ∨ F.beginAt j < t →
    E.beginAt j = F.beginAt j ∧ E.start j = F.start j ∧ E.role j = F.role j
  resolved : ∀ j, E.beginAt j < t → E.loaded t lag j →
    E.finish j = F.finish j ∧ E.last j = F.last j ∧
    (E.role j = .slot → (E.weak j ↔ F.weak j))
  channel : ∀ i j, E.beginAt i < t → E.loaded t lag i →
    E.finish i < E.beginAt j → E.beginAt j < t → E.visible t j →
    (E.predicts i j ↔ F.predicts i j) ∧ (E.past j i ↔ F.past j i)

/-- Non-table input for a possible ordinary award. All conditions
are relative to its actual payment instant. Early maturity is not
required of an explicitly installed owner. -/
structure Opening (i : I) (t lag : Nat) : Prop where
  timely : E.Timely i
  now : E.hits i = t
  ordinary : E.terminal i = false
  mature : E.matureBy t lag i
  normal : E.general i = false → ∀ j, E.role j = .visit →
    E.beginAt j < t → E.start j < E.block t

theorem by_event {t : Nat} {i : I} (past : E.start i < E.block t) :
    E.beginAt i < t := by
  by_cases out : t ≤ E.beginAt i
  · have late : E.block t ≤ E.start i := E.monotone out
    omega
  omega

theorem loadedBy {i : I} {t lag : Nat} (m : E.matureBy t lag i) :
    E.loaded t lag i := by
  rcases m with h|h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem Opening.seen {i : I} {t lag : Nat} (x : E.Opening i t lag) :
    E.beginAt i < t := by
  have := x.timely.active
  have := x.now
  have := E.ordered i
  omega

namespace Disclosed
variable {E F : Episode I} {i j : I} {t lag : Nat} (s : E.Disclosed F t lag)
include s

theorem flip : F.Disclosed E t lag := by
  refine ⟨s.positive,s.scale.symm,s.current.symm,?_,?_,?_⟩
  · intro j p
    obtain ⟨a,b,c⟩ := s.openKey _ p.symm
    exact ⟨a.symm,b.symm,c.symm⟩
  · intro j p l
    obtain ⟨a,b,c⟩ := s.openKey _ (Or.inr p)
    have ok : E.loaded t lag j := by
      unfold loaded; rw [b,c,s.current]; exact l
    obtain ⟨u,v,w⟩ := s.resolved j (by omega) ok
    exact ⟨u.symm,v.symm,fun low => (w (c.trans low)).symm⟩
  · intro i j p l o before col
    obtain ⟨a,b,c⟩ := s.openKey _ (Or.inr p)
    obtain ⟨x,y,z⟩ := s.openKey _ (Or.inr before)
    have ok : E.loaded t lag i := by
      unfold loaded; rw [b,c,s.current]; exact l
    have present : E.visible t j := by
      unfold visible; rw [z,y,s.current]; exact col
    have endi := (s.resolved i (by omega) ok).1
    obtain ⟨u,v⟩ := s.channel i j (by omega) ok (by omega) (by omega) present
    exact ⟨u.symm,v.symm⟩

/-- To transfer the check on a future opening, no information about
its mate, weak comparison, target or prediction is needed. -/
theorem horizon (p : E.beginAt i < t) (loaded : E.loaded t lag i)
    (order : E.finish i < E.beginAt j) (seen : E.beginAt j < t) :
    E.near i j ↔ F.near i j := by
  obtain ⟨_,_,role⟩ := s.openKey _ (Or.inl p)
  obtain ⟨b,jstart,kind⟩ := s.openKey _ (Or.inl seen)
  obtain ⟨u,v,_⟩ := s.resolved i p loaded
  rw [E.forward_near order,F.forward_near (by omega),role,kind,jstart,v,s.scale]

theorem allowed (p : E.beginAt i < t) (m : E.matureBy t lag i)
    (ordinary : E.terminal i = false) (h : E.Allowed i) : F.Allowed i := by
  obtain ⟨bi,si,ri⟩ := s.openKey _ (Or.inl p)
  obtain ⟨_,_,weak⟩ := s.resolved i p (E.loadedBy m)
  have current := s.current
  have scale := s.scale
  have positive := s.positive
  refine ⟨?_,?_,?_⟩
  · intro j before remote
    have Bj := F.ordered j
    have seen : F.beginAt j < t := by omega
    have fresh := F.first (by omega : F.beginAt j < F.beginAt i)
    have mature : E.start i + E.K + lag ≤ E.block t :=
      m.resolve_left (by rw [ri]; exact fresh)
    have loaded : F.loaded t lag j := by
      have early : F.start j ≤ F.start i := F.monotone (by omega)
      exact Or.inr (by omega)
    have visible : F.visible t i := Or.inr (by omega)
    have far := s.flip.horizon seen loaded before (by omega)
    have eq := (s.flip.channel j i seen loaded before (by omega) visible).2
    have first := (s.flip.resolved j seen loaded).1
    exact eq.mpr (h.earlier _ (by omega) (fun near => remote (far.mpr near)))
  · intro isSlot _
    have slot := ri.trans isSlot
    apply (weak slot).mp
    apply h.low slot
    exact ordinary
  · intro j adjacent
    obtain ⟨v,l,e,f⟩ := adjacent
    have mature : E.start i + E.K + lag ≤ E.block t :=
      m.resolve_left (by rw [ri,v]; decide)
    have jseen : F.beginAt j < t := F.by_event (by omega)
    obtain ⟨bj,sj,rj⟩ := s.openKey _ (Or.inr jseen)
    have early : E.loaded t lag j := Or.inr (by omega)
    obtain ⟨_,finish,w⟩ := s.resolved j (by omega) early
    have near : E.adjacent i j := ⟨ri.trans v,rj.trans l,by omega,by omega⟩
    exact fun ok => h.high _ near ((w (rj.trans l)).mpr ok)


theorem prediction (x : E.Opening i t lag) (y : F.Opening i t lag)
    (mode : E.general i = F.general i) (h : E.Tests i) : F.Tests i := by
  intro j first last remote present
  have current := s.current
  have et : E.hit i = E.block t := congrArg _ x.now
  have ft : F.hit i = F.block t := congrArg _ y.now
  have given : E.beginAt i < t := Opening.seen E x
  have known := E.loadedBy x.mature
  have fi := (s.resolved i given known).1
  have before : F.beginAt j < t := by have := y.now; omega
  obtain ⟨b,c,r⟩ := s.openKey j (Or.inr before)
  have early : E.finish i < E.beginAt j := by omega
  have observed : E.beginAt j < t := by omega
  have noSkip : ¬ E.skip i j := by
    rintro ⟨v,term|⟨general,hit⟩⟩
    · rw [x.ordinary] at term; contradiction
    · exact present ⟨r.symm.trans v,Or.inr ⟨mode.symm.trans general,by omega⟩⟩
  have available : E.visible t j := by
    cases f : E.role j with
    | slot => exact Or.inl f
    | old =>
      have := E.ordered i
      exact False.elim (E.first (by omega : E.beginAt i < E.beginAt j) f)
    | visit =>
      right
      cases gen : E.general i with
      | false => exact x.normal gen j f observed
      | true =>
        have earlyTime : E.start j ≤ E.block t := E.monotone (Nat.le_of_lt observed)
        by_cases eq : E.start j = E.block t
        · exact False.elim (noSkip ⟨f,Or.inr ⟨gen,by omega⟩⟩)
        omega
  have applies := s.horizon given known early observed
  have agree := (s.channel i j given known early observed available).1
  have late : E.beginAt j < E.hits i := by rw [x.now]; exact observed
  exact agree.mp (h j early late (fun near => remote (applies.mp near)) noSkip)

theorem wins (x : E.Opening i t lag) (y : F.Opening i t lag)
    (mode : E.general i = F.general i) (h : E.Wins i) : F.Wins i :=
  ⟨s.allowed (Opening.seen E x) x.mature x.ordinary h.toAllowed,
   y.timely,s.prediction x y mode h.tests⟩

theorem determined (x : E.Opening i t lag) (y : F.Opening i t lag)
    (mode : E.general i = F.general i) : E.Wins i ↔ F.Wins i :=
  ⟨s.wins x y mode,s.flip.wins y x mode.symm⟩

/-- Conservative survival is a different query. It never needs the
target to exist, or indeed any prediction after the old cutoff. -/
theorem survives {cut : Nat}
    (cutoff : cut ≤ E.block t) (seen : E.beginAt i < t)
    (m : E.matureBy t lag i) (nonterm : F.terminal i = false)
    (h : E.Survives i cut) : F.Survives i cut := by
  refine ⟨s.allowed seen m h.ordinary h.toAllowed,nonterm,?_⟩
  intro j first old far
  have current := s.current
  have visible : F.beginAt j < t := F.by_event (by omega)
  obtain ⟨u,v,_⟩ := s.openKey j (Or.inr visible)
  have loaded := E.loadedBy m
  have finish := (s.resolved i seen loaded).1
  have before : E.finish i < E.beginAt j := by omega
  have late : E.beginAt j < t := by omega
  have enough : E.visible t j := Or.inr (by omega)
  have same := (s.channel i j seen loaded before late enough).1
  have cross := s.horizon seen loaded before late
  exact same.mp (h.tests _ before (by omega) (fun near => far (cross.mp near)))

end Disclosed
end GSH.Control.Episode
