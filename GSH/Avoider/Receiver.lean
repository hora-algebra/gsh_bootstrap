module

public import GSH.Avoider.Observation

@[expose] public section

/-!
The receiving predicate. Its word is a factor in isolation. In
particular it has neither a site on the left of the cut nor a
sender's claim as a parameter. Every candidate signal required by
the trial is checked. A nonempty candidate list is required.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {A : Lang α} {D : Reader α M V}
  {T : Action α M V} {w u v : Word α} {c p q θ : Nat} {s : Signal M V}
  {S J Q : Probe V} {h : Claim M V}

namespace Reader
def receive (D : Reader α M V) (T : Action α M V) (d : Scale)
    (Q : Probe V) (w : Word α) :=
  d.R≤Q.pos ∧ Q.pos≤d.L/2 ∧ D.site d (window d w) Q.pos ∧
    ∃ h θ L, D.arm d (window d w) 0 h θ L ∧ θ≤2*d.H ∧ (∃ s, L s) ∧
    ∀ s, L s →
      (D.synthetic T d (window d w) θ s).offered d.H h (Q.offset d.H) ∧
      (D.synthetic T d (window d w) θ s).resolve T ⟨0,h.seen,h.x⟩ h.past (Q.offset d.H)

theorem receive_same (eq : window d w=window d u) :
    D.receive T d Q w ↔ D.receive T d Q u := by unfold receive; rw [eq]

theorem receive_append (room : 1000*d.L≤u.length) :
    D.receive T d Q (u++v) ↔ D.receive T d Q u :=
  receive_same (window_append room)

theorem receive_site (r : D.receive T d Q w) (room : 1000*d.L≤w.length) :
    (D.line T d w).site Q.pos :=
  (Reader.lineTake (by have := r.2.1; omega) room).mp (Or.inl r.2.2.1)

theorem receive_start (site : (D.line T d w).site (Q.pos+c))
    (low : d.R≤Q.pos) (cap : Q.pos≤d.L/2) (room : c+1000*d.L≤w.length) :
    D.site d (window d (w.drop c)) Q.pos := by
  have known : 1000*d.L≤(w.drop c).length := by rw [List.length_drop]; omega
  have live := (Reader.lineDrop w low (show c≤w.length by omega)).mpr site
  exact Reader.head ((Reader.lineTake (by omega) known).mpr live) (by
    rw [window_length known]; omega)

theorem common (site : D.site d w J.pos) (send : (D.line T d w).dispatch T S J h)
    (cut : d.H≤c) (eq : c+θ=D.theta d w J.pos+d.H) :
    Chart.Common (D.synthetic T d (window d (w.drop c)) θ (D.sig d w J.pos))
      (D.line T d w) (c-d.H) d.H (d.H+d.R) ⟨0,h.seen,h.x⟩ J := by
  have := d.localData
  exact ⟨ghost,Or.inl site,
    by change d.H≤θ+2*d.H; omega,
    by change _≤θ+d.lead; unfold Scale.lead; omega,
    by change θ+(c-d.H)=D.theta d w J.pos; omega,
    rfl,send.history.symm,send.scalar.symm⟩
end Reader

namespace Inputs
variable (inp : Inputs A T d D)
include inp

theorem boundary (her : Hereditary A) (hw : A w) (start : (D.line T d w).site S.pos)
    (cut : d.H≤c) (room : c+1000*d.L≤w.length) (lo : J.pos≤c) (hi : c≤J.pos+d.H)
    (send : (D.line T d w).dispatch T S J h) (left : D.left (part w J.pos c) h)
    (receive : D.receive T d Q (w.drop c)) :
    (D.line T d w).Reach T S (Q.offset c) := by
  have := d.localData
  have ok := inp.valid hw
  have site := Reader.head (ok.outgoing_site start send) (by omega)
  obtain ⟨low,cap,_,r,θ,L,arm,tick,⟨s,old⟩,checks⟩ := receive
  have right := (D.armWindow d w c r θ L).mp arm
  rcases inp.contact _ hw _ site (by omega) _ lo hi _ _ _ _ left right with hit|⟨rfl,eq,trueSignal⟩
  · obtain ⟨z,margin,_,view⟩ := inp.observe her hw cut room tick s
    have offered := (view.offer_window cut cap margin).mp (checks _ old).1
    exact ok.disagree start lo hi send offered hit
  obtain ⟨z,margin,_,view⟩ := inp.observe her hw cut room tick (D.sig d w J.pos)
  have common := Reader.common site send cut eq
  have proof := (view.resolve_window cut lo low cap margin common).mp (checks _ trueSignal).2
  have honest := inp.honest hw (show J.pos+1+4*d.gap≤w.length by omega)
  exact (ok.agree start honest (D.laws T d w) send (by omega)
    (by change J.pos<Q.pos+c; omega)).mp proof

theorem deliver (her : Hereditary A) (hw : A w) (start : (D.line T d w).site S.pos)
    (cut : d.H≤c) (room : c+1000*d.L≤w.length) (lo : J.pos≤c)
    (send : (D.line T d w).dispatch T S J h)
    (offer : (D.line T d w).offered c h (Q.offset c))
    (path : (D.line T d w).Reach T S (Q.offset c))
    (low : d.R≤Q.pos) (cap : Q.pos≤d.L/2)
    {L : Signal M V → Prop} (right : D.arm d w c h θ L)
    (eq : c+θ=D.theta d w J.pos+d.H) (old : L (D.sig d w J.pos))
    (list : ∀ s, L s → s=D.sig d w J.pos ∨ Direct T h h s) :
    D.receive T d Q (w.drop c) := by
  have := d.localData
  have ok := inp.valid hw
  have site := Reader.head (ok.outgoing_site start send) (by omega)
  have startQ := Reader.receive_start (Q:=Q) (c:=c) (ok.reached_site start path)
    low cap room
  have tick : θ≤2*d.H := by
    have := inp.bound ((w.drop J.pos).take (3*d.gap))
    unfold Reader.theta at eq
    omega
  refine ⟨low,cap,startQ,h,θ,L,(D.armWindow _ _ _ _ _ _).mpr right,tick,⟨_,old⟩,?_⟩
  intro s candidate
  obtain ⟨z,margin,_,view⟩ := inp.observe her hw cut room tick s
  have localOffer := (view.offer_window cut cap margin).mpr offer
  refine ⟨localOffer,?_⟩
  rcases list s candidate with rfl|changed
  · have common := Reader.common site send cut eq
    have honest := inp.honest hw (show J.pos+1+4*d.gap≤w.length by omega)
    have verified := (ok.agree start honest (D.laws T d w) send (by omega)
      (by change J.pos<Q.pos+c; omega)).mpr path
    exact (view.resolve_window cut lo low cap margin common).mpr verified
  have fresh : h.seen.misses h.want.u := by rw [←send.history]; exact send.passes
  have past : remembered h.seen h.past := by rw [←send.history]; exact send.previous
  exact view.small.changed (c:=d.H) (J:=⟨0,h.seen,h.x⟩) Reader.ghost (Nat.zero_le _) (by simp) rfl fresh past
    localOffer changed

/-- Locate a complete pair of factor tests in the prescribed
interval. The received restart is inside the next factor, with
more than the requisite past. -/
theorem split (her : Hereditary A) (hw : A w) (start : (D.line T d w).site S.pos)
    (early : S.pos≤d.L) (long : 3000*d.L≤w.length) :
    ∃ c J h Q, 1000*d.L≤c ∧ c≤2000*d.L ∧ J.pos≤c ∧ c≤J.pos+d.H ∧
      (D.line T d w).dispatch T S J h ∧ D.left (part w J.pos c) h ∧
      D.receive T d Q (w.drop c) := by
  let C := D.line T d w
  have ok := inp.valid hw
  have := d.localData
  obtain ⟨P,path,lower,upper⟩ :=
    ok.pass_raw T start (q:=1200*d.L) (by omega)
  have far : C.cost S.pos+110*d.G≤C.cost P.pos := by
    have move := C.monotone (show S.pos+d.L/10≤P.pos by omega)
    have enough : C.cost S.pos+200*d.G≤C.cost (S.pos+d.L/10) := ok.many S.pos
    omega
  obtain ⟨J,h,send,step,limit,offers⟩ := ok.schedule start path far
  have site := Reader.head (ok.outgoing_site start send) (by omega)
  obtain ⟨c,θ,L,lo,hi,left,right,eq,old,list⟩ :=
    inp.supply _ hw _ site (by omega) h
  let Q : Probe V := ⟨P.pos-c,P.seen,P.x⟩
  have shift : Q.offset c=P :=
    Probe.ext (by change P.pos-c+c=P.pos; omega) rfl rfl
  refine ⟨c,J,h,Q,by omega,by omega,lo,hi,send,left,?_⟩
  exact inp.deliver her hw start (by omega) (by omega) lo send
    (by rw [shift]; exact offers _ lo hi) (by rwa [shift])
    (by change d.R≤P.pos-c; omega) (by change P.pos-c≤d.L/2; omega)
    right eq old list
end Inputs
end
end GSH.Avoider
