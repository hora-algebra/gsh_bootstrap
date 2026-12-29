module

public import GSH.Avoider.Path

@[expose] public section

/-!
Strict causality of the outgoing record. The top site z itself
is never queried for a signal or a time. All older forecasts,
including the unpaid ones, are accounted for by the last default
segment of the settled prefix computation.
-/
set_option autoImplicit false
namespace GSH.Avoider.Chart
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {C F : Chart d M V}
  {T : Action α M V} {b l z n a m p q : Nat} {S B P J : Probe V}
  {past : Option (Prior M V)} {h : Claim M V}

def dispatch (C : Chart d M V) (T : Action α M V) (S J : Probe V) (h : Claim M V) :=
  ∃ B n, C.Track T S B n ∧ ¬C.rejected T B n ∧ C.report T B n h.past ∧
    C.walk T B n=J ∧ h.seen=J.seen ∧ h.x=J.x ∧ h.seen.misses h.want.u

namespace Link
variable (view : Link C F 0 b l z)
include view

theorem flip (high : l≤z) : Link F C 0 b l z := by
  refine ⟨view.full,view.small,view.observed,
    (view.sites z high (Nat.le_refl _)).mp view.tip,?_,?_,?_,?_⟩
  · exact fun i lo hi => (view.sites i lo hi).symm
  · intro i lo hi ft
    exact (view.clocks _ lo hi ((view.sites _ lo (by omega)).mpr ft)).symm
  · intro i lo hi ft
    exact (view.signals _ lo hi ((view.sites _ lo (by omega)).mpr ft)).symm
  exact fun _ _ lo mid hi => (view.products _ _ lo mid hi).symm

theorem walk_eq (site : C.site B.pos) (lo : l≤B.pos) (hi : (C.walk T B n).pos≤z) :
    C.walk T B n=F.walk T B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have live := view.small.walk_site T site n
    have start := view.small.walking T site n
    have past := view.small.walk_strict T site (show n<n+1 by omega)
    have a := view.ordinary live (by omega) (by omega)
    have eq := view.regular T a hi
    simp only [Probe.zero] at eq
    rw [Chart.walk,Chart.walk,eq,ih (by omega)]

theorem previous (site : C.site B.pos) (lo : l≤B.pos) (hi : (C.walk T B n).pos≤z)
    (lt : a<n) :
    Common C F 0 b l (C.walk T B a) (F.walk T B a) := by
  have past := view.small.walk_strict T site lt
  have start := view.small.walking T site a
  rw [←view.walk_eq site lo (by omega)]
  exact view.ordinary (view.small.walk_site T site _) (by omega) (by omega)

theorem clean (site : C.site B.pos) (lo : l≤B.pos) (hi : (C.walk T B n).pos≤z)
    (free : C.clean T B n) : F.clean T B n := by
  intro a lt q early yes
  rw [←view.walk_eq site lo hi] at early
  exact free _ lt _ early ((view.jump (view.previous site lo hi lt) (q:=q) (by omega)).mpr yes)

theorem opens (site : C.site B.pos) (lo : l≤B.pos) (hi : q≤z)
    (pay : C.opens T B n q) : F.opens T B n q ∧
      C.pay T (C.walk T B n) q=F.pay T (F.walk T B n) q := by
  have prev := view.small.walk_site T site n
  obtain ⟨dest,_,_,lower,_⟩ := view.small.jumping prev pay.1
  have start := view.small.walking T site n
  have := d.scale
  have sync := view.ordinary prev (by omega) (by omega)
  have eq := view.walk_eq site lo (show (C.walk T B n).pos≤z by omega)
  have common : Common C F 0 b l (C.walk T B n) (F.walk T B n) := by
    rw [←eq]; exact sync
  have same := view.pay T common dest (by omega) hi
  rw [Probe.zero] at same
  refine ⟨⟨(view.jump common hi).mp pay.1,?_⟩,same⟩
  intro a lt t early yes
  exact pay.2 _ lt _ early
    ((view.jump (view.previous site lo (n:=n) (T:=T) (by omega) lt) (q:=t) (by omega)).mpr yes)

theorem reset (site : C.site S.pos) (lo : l≤S.pos) (hi : B.pos≤z)
    (r : C.Reset T S B) : F.Reset T S B := by
  induction r with
  | home => exact .home _
  | @take P n q U op tail ih =>
    have past := view.small.paidPast site op tail
    obtain ⟨hit,eq⟩ := view.opens site lo (by omega) op
    refine .take hit ?_
    rw [←eq]
    exact ih (view.small.reached_site site (view.small.payment site op))
      (by change l≤q; omega) hi

theorem track (site : C.site S.pos) (lo : l≤S.pos) (hi : (C.walk T B n).pos≤z)
    (h : C.Track T S B n) :
    F.Track T S B n ∧ C.walk T B n=F.walk T B n := by
  have orig := view.small.base site h.start
  have := view.small.ordered_reach site (view.small.restarted site h.start)
  have := view.small.walking T orig n
  exact ⟨⟨view.reset site lo (by omega) h.start,view.clean orig (by omega) hi h.openEnd⟩,
    view.walk_eq orig (by omega) hi⟩

theorem survives (site : C.site B.pos) (lo : l≤B.pos) (hi : (C.walk T B n).pos≤z) :
    C.survives T B n a ↔ F.survives T B n a := by
  constructor
  · rintro ⟨lt,window,pass,inW⟩
    have start := view.previous site lo hi lt
    refine ⟨lt,window,start.gate.mp pass,?_⟩
    intro i gt past
    rw [←start.instruction,←(view.previous site lo hi past).instruction]
    exact inW i gt past
  rintro ⟨lt,window,pass,inW⟩
  have start := view.previous site lo hi lt
  refine ⟨lt,window,start.gate.mpr pass,?_⟩
  intro i gt past
  rw [start.instruction,(view.previous site lo hi past).instruction]
  exact inW i gt past

theorem due (site : C.site B.pos) (lo : l≤B.pos) (hi : (C.walk T B n).pos≤z)
    (lt : a<n) : C.due T B a=F.due T B a := by
  unfold Chart.due
  rw [(view.previous site lo hi lt).instruction]

theorem rejected (site : C.site B.pos) (lo : l≤B.pos) (hi : (C.walk T B n).pos≤z) :
    C.rejected T B n ↔ F.rejected T B n := by
  constructor
  · rintro ⟨i,h,k⟩
    exact ⟨i,(view.survives site lo hi).mp h,by rwa [←view.due site lo hi h.1]⟩
  rintro ⟨i,h,k⟩
  exact ⟨i,(view.survives site lo hi).mpr h,by rwa [view.due site lo hi h.1]⟩

theorem pending (site : C.site B.pos) (lo : l≤B.pos) (hi : (C.walk T B n).pos≤z) :
    C.pending T B n a ↔ F.pending T B n a := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨(view.survives site lo hi).mp h,by rwa [←view.due site lo hi h.1]⟩
  rintro ⟨h,k⟩
  exact ⟨(view.survives site lo hi).mpr h,by rwa [view.due site lo hi h.1]⟩

theorem stash (site : C.site B.pos) (lo : l≤B.pos) (hi : (C.walk T B n).pos≤z)
    (lt : a<n) : C.stash T B n a=F.stash T B n a := by
  have common := view.previous site lo hi lt
  have raw := view.small.after common.small (view.small.walk_site T site n)
      (view.small.walk_strict T site lt)
  have prod := view.products _ _ common.raw raw hi
  have finish := common.endAt
  simp only [Nat.add_zero] at prod finish
  rw [finish,view.walk_eq site lo hi] at prod
  simp only [Chart.stash,view.due site lo hi lt,prod,common.signal,finish,view.walk_eq site lo hi]

theorem report (site : C.site B.pos) (lo : l≤B.pos) (hi : (C.walk T B n).pos≤z)
    (r : C.report T B n past) : F.report T B n past := by
  rcases r with ⟨none,no⟩|⟨a,p,eq⟩
  · exact Or.inl ⟨none,fun i e => no i ((view.pending site lo hi).mpr e)⟩
  exact Or.inr ⟨a,(view.pending site lo hi).mp p,by rwa [←view.stash site lo hi p.1.1]⟩

theorem dispatch (site : C.site S.pos) (lo : l≤S.pos) (hi : J.pos≤z)
    (m : C.dispatch T S J h) : F.dispatch T S J h := by
  obtain ⟨B,n,tr,safe,shown,rfl,extra⟩ := m
  have orig := view.small.base site tr.start
  have start := Nat.le_trans lo (view.small.ordered_reach site (view.small.restarted site tr.start))
  obtain ⟨track,eq⟩ := view.track site lo hi tr
  exact ⟨B,n,track,fun bad => safe ((view.rejected orig start hi).mpr bad),
    view.report orig start hi shown,eq.symm,extra⟩

end Link
end
end GSH.Avoider.Chart
