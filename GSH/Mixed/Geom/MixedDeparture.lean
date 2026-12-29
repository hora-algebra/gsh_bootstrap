module

public import GSH.Mixed.Geom.LowPrefix

@[expose] public section

/-! A high sender into a low receiver sees the literal prefix.
Any explicit alteration permitted by the test lies in the
bounded seam interval. No additional break is made there. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}

namespace Panel

theorem not_explicit (active : U.frame.kind≠.passive) : ¬U.Explicit x := by
  obtain ⟨_,a,s,d⟩ := U.ready.active active
  rintro (⟨_,t|t⟩|⟨_,t⟩)
  · rw [s] at t;contradiction
  · exact t a
  · exact t d

theorem Actual.after (act : U.Actual y) (pos : K.runs w=l++Z.run::r) (other : Z.At y l r)
    (mem : U.run∈r) : Z.stop≤U.start := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
  have split : K.runs w=(l++Z.run::u)++U.run::v := by rw [pos];simp [List.append_assoc]
  have right := act.from_head split
  have after := other.rest.split.1.increasing
  have date : Z.date≤U.first := by
    rw [first,right.fromPrior,Control.next_append,←other.fromPrior]
    exact Nat.le_trans after U.ok.run.out_le_input
  have := act.coords
  have := other.coords
  have := K.coord_mono w date
  omega

end Panel

namespace Group.Receiver
variable (recv : Receiver K w Q)
include recv

theorem gap (text : t=K.project w T y) (route : Route P w l (Q.run::r) a (Q.first R) m)
    (exit : (K.next w .first (l++m)).out≤Q.first R) :
    ∃ Z : Panel K w T t, Z.At y (l++m) r ∧ Z.run=Q.run ∧
      Z.fromRight Q.x=Join.contact K w l a ∧
      Z.start≤Z.fromRight Q.x ∧ Z.fromRight Q.x+90*(g.base:Int)≤Z.stop := by
  obtain ⟨Z,u,e⟩ := Panel.at_list text route.join.order
  have eq := route.join.receiver u e rfl
  rw [←e] at eq
  exact ⟨Z,u,e,eq,recv.long e (by rw [u.fromPrior];exact exit)⟩

theorem sends (text : t=K.project w T y)
    (route : Route P w l (Q.run::r) a (Q.first R) m) (inc : Incoming K w a)
    (enter : (K.next w .first l).out≤a)
    (exit : (K.next w .first (l++m)).out≤Q.first R)
    (cold : ∀ F∈m, K.kind (F.count R)=.passive)
    (guard : CoverLeft R w n a) (fix : c+K.loss w .first l=a)
    (early : n+c<x+a) (late : x≤c) (mark : (observed T R t x).2≠none) :
    c≤x+seamMargin K := by
  obtain ⟨Z,k,e,spot,_,length⟩ := recv.gap text route exit
  have := K.scales
  have := g.positive
  have := Z.bounds
  unfold Join.contact at spot
  obtain ⟨U,act,why⟩ := Panel.marks text (x:=x) (by omega) mark
  have order := route.join.order
  have mem := (K.mem_runs w).mpr U.ok.run
  rw [order] at mem
  have read := recv.view text route enter exit guard fix
  rcases List.mem_append.mp mem with prior|later
  · rcases List.mem_append.mp prior with earlier|middle
    · have safe := route.on_left guard recv.good rfl rfl
      rw [List.append_assoc] at order
      rcases why with h|⟨rfl,active,extra⟩
      · exact (act.no_explicit_left order safe earlier (by omega) h).elim
      have := route.join.length
      have := recv.good.bounds
      exact (act.no_bridge_prefix inc read (by omega) active order safe earlier enter
        fix (by omega) extra).elim
    rcases why with h|⟨_,active,_⟩
    · have := route.marks act middle h
      unfold Join.contact at this
      omega
    exact (active (cold _ middle)).elim
  rw [←e] at later order
  rcases List.mem_cons.mp later with same|later
  · have eq := act.same_run (show Z.Actual y from ⟨_,_,k⟩) same
    subst U
    rcases why with h|⟨x',_⟩
    · exact (Panel.not_explicit (U:=Z) (by rw [Z.bits.1,e];exact recv.active) h).elim
    omega
  have := act.after order k later
  have := U.bounds
  rcases why with h|⟨x',_⟩
  · have := h.range
    omega
  omega

end Group.Receiver
end
end GSH.Mixed.Geom
