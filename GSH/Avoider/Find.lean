module

public import GSH.Avoider.Resolve

@[expose] public section

/-!
Two separated bands suffice for an outgoing probe. The second
origin would have to survive across the first endpoint or else
be the same as the first origin. Four excluded countdowns from a
single origin cannot cover both bands.
-/
set_option autoImplicit false
namespace GSH.Avoider.Chart
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {C : Chart d M V}
  {T : Action α M V} {P S B Q U : Probe V} {n m a b q : Nat}

theorem cost_lt (h : C.cost a<C.cost b) : a<b := by
  apply Nat.lt_of_not_le
  intro rev
  have := C.monotone rev
  omega

namespace Valid
variable (ok : C.Valid)
include ok

theorem delay (site : C.site B.pos) (lt : a+99≤n) :
    C.cost (C.walk T B a).pos+98*d.G<C.cost (C.walk T B n).pos := by
  have run := (ok.summed (ok.walk_site T site a) 99).1
  rw [←C.walk_pos T,←C.walk_add] at run
  have := C.monotone (ok.walk_order T site lt)
  have := show d.G=1000000*d.R from rfl
  have := d.source
  omega

theorem close_four (site : C.site B.pos) (bound : n≤m+3) :
    C.cost (C.walk T B n).pos<C.cost (C.walk T B m).pos+4*d.G := by
  have run := (ok.summed (ok.walk_site T site m) 3).2
  rw [←C.walk_pos T,←C.walk_add] at run
  have := C.monotone (ok.walk_order T site bound)
  have := show d.G=1000000*d.R from rfl
  have := d.source
  omega

theorem reject_once (site : C.site S.pos) (x : C.Track T S B n)
    (y : C.Track T S U m)
    (far : C.cost (C.walk T B n).pos+4*d.G≤C.cost (C.walk T U m).pos)
    (near : C.cost (C.walk T U m).pos≤C.cost (C.walk T B n).pos+10*d.G)
    (first : C.rejected T B n) : ¬C.rejected T U m := by
  rintro ⟨b,live,expired,endTime⟩
  obtain ⟨a,old,missed,early⟩ := first
  have prev := ok.base site x.start
  have curr := ok.base site y.start
  have distA : a+99≤n := Nat.le_trans
    (Nat.add_le_add_left (C.instruction (C.walk T B a)).packet.bounds.1 a) missed
  have distB : b+99≤m := Nat.le_trans
    (Nat.add_le_add_left (C.instruction (C.walk T U b)).packet.bounds.1 b) expired
  have := ok.delay (T:=T) prev distA
  have := ok.delay (T:=T) curr distB
  have := d.scale
  have crossed : (C.walk T B a).pos<(C.walk T U m).pos := cost_lt (C:=C) (by omega)
  have met : (C.walk T U b).pos<(C.walk T B n).pos := cost_lt (C:=C) (by omega)
  have same : B=U := by
    rcases Nat.le_total B.pos U.pos with ord|ord
    · have := ok.walking T curr b
      exact ok.same_segment site x y.start ord (by omega)
    have := ok.walking T prev a
    exact (ok.same_segment site y x.start ord (by omega)).symm
  subst U
  have left : a<m := by
    apply Nat.lt_of_not_le
    intro bad
    have := ok.walk_order T prev bad
    omega
  have right : b<n := by
    apply Nat.lt_of_not_le
    intro bad
    have := ok.walk_order T prev bad
    omega
  have same := C.same_survivor T old live left right
  subst b
  have := ok.close_four (T:=T) prev (n:=m) (m:=n) (by omega)
  omega

theorem outgoing (site : C.site S.pos) (path : C.Reach T S Q)
    (far : C.cost S.pos+110*d.G≤C.cost Q.pos) :
    ∃ B n, C.Track T S B n ∧ ¬C.rejected T B n ∧
      C.cost (C.walk T B n).pos+100*d.G≤C.cost Q.pos ∧
      C.cost Q.pos≤C.cost (C.walk T B n).pos+110*d.G := by
  obtain ⟨B,n,x,lo,hi⟩ := ok.fill_to site path (t:=C.cost Q.pos-110*d.G)
    (by omega) (by omega)
  have := show d.G=1000000*d.R from rfl
  by_cases old : C.rejected T B n
  · obtain ⟨U,m,y,l,u⟩ := ok.fill_to site path (t:=C.cost Q.pos-102*d.G)
      (by omega) (by omega)
    have safe := ok.reject_once site x y (by omega) (by omega) old
    exact ⟨U,m,y,safe,by omega,by omega⟩
  exact ⟨B,n,x,old,by omega,by omega⟩

/-- Joint choice before any physical trial. The trial lemma can
change the cut and the unspecified candidate tuple freely. -/
theorem prepare (site : C.site S.pos) (path : C.Reach T S Q)
    (far : C.cost S.pos+110*d.G≤C.cost Q.pos) :
    ∃ B n, ∃ h : Claim M V,
      C.Track T S B n ∧ ¬C.rejected T B n ∧ C.report T B n h.past ∧
      h.seen=(C.walk T B n).seen ∧ h.x=(C.walk T B n).x ∧ h.seen.misses h.want.u ∧
      h.y=Q.x ∧ h.want.packet.give=Q.seen ∧
      (∀ c, (C.walk T B n).pos≤c → c≤(C.walk T B n).pos+d.H →
        C.clear c h.want.packet.bit (3*d.H) ∧ C.aim c h.want.packet Q.pos ∧
        C.covered c h.want.packet.bit h.want.W Q.pos) ∧
      (C.walk T B n).pos+d.G≤Q.pos ∧ Q.pos<(C.walk T B n).pos+d.L/10 := by
  obtain ⟨B,n,seen,safe,lo,hi⟩ := ok.outgoing site path far
  obtain ⟨past,report⟩ := C.report_exists T B n
  let J := C.walk T B n
  have orig : C.site J.pos := ok.tracked site seen
  have dest := ok.reached_site site path
  obtain ⟨u,new⟩ := History.avoid J.seen
  obtain ⟨e,clear⟩ := ok.offer orig
  obtain ⟨r,eq,pass,target⟩ := ok.can_name orig dest e lo hi Q.seen
  have tick := ok.tick J.pos orig
  have enough := (ok.aimed tick.1 tick.2 target).2.2.2
  let W := C.predict (C.theta J.pos) r.bit
  let h : Claim M V := ⟨⟨u,W,r⟩,J.x,Q.x,J.seen,past⟩
  refine ⟨B,n,h,seen,safe,report,rfl,rfl,new,rfl,pass,?_,enough⟩
  intro c l k
  change J.pos≤c at l
  change c≤J.pos+d.H at k
  have sel : C.clear c r.bit (3*d.H) := by rw [eq]; exact clear _ l k
  have common := C.steady sel (φ:=C.theta J.pos) (by omega) (by omega)
  have forecast := ok.forecasts tick.1 tick.2 target
  change C.clear c r.bit _ ∧ C.aim c r _ ∧ C.covered c r.bit W _
  refine ⟨sel,?_,?_⟩
  · unfold aim advance
    rw [common]
    exact target
  · unfold covered advance
    rw [common]
    exact forecast

end Valid
end
end GSH.Avoider.Chart
