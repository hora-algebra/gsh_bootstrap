module

public import GSH.Mixed.Geom.Stamped

@[expose] public section

/-! Transport the same joined argument through any number of
intervening groups. A terminal low right gives the same preview
bound as the longer shifted high alternative. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {B Q : Group α} {q : List (Group α)}
  {a b : Nat} {c : Int} {P : Pins K}

namespace Group

def Tail (P : Pins K) (w : Word α) (B : Group α) : Prop :=
  RightTest P w (B.last R) ∨ ∃ Q, Meets K w B Q ∧ Q.Many K

theorem Tail.cap (tail : Tail P w B)
    (good : B.Good K w) (small : B.Small g) (enter : p.out≤B.first R) : Cap K w B p := by
  rcases tail with test|⟨Q,meet,many⟩
  · exact good.final_cap test p
  · exact meet.cap_ok many small enter

theorem Meets.transport (m : Meets K w B Q) (small : B.Small g)
    (early : (K.next w .first l).out≤B.first R) :
    Join.contact K w (l++[B.run]) (Q.first R)=Join.contact K w l (B.first R) := by
  unfold Join.contact
  rw [Control.loss_append,Control.loss,Control.loss,Nat.add_zero,←m.junction]
  have := m.left.loss small early
  omega

theorem trace_head (good : B.Good K w) (small : B.Small g)
    (enter : (K.next w .first l).out≤B.first R)
    (close : Close K w B (K.next w .first l)) (tail : Tail P w B)
    (pos : K.runs w=l++B.run::r) (actual : U.Actual y) (eq : U.run=B.run) :
    Trace K w B U.prior (Join.contact K w l (B.first R)) U.start := by
  rw [←eq] at pos
  have h := actual.from_head pos
  rw [h.fromPrior]
  refine ⟨good,small,enter,tail.cap good small enter,close,?_⟩
  have spot := h.shift.1
  rw [←h.fromPrior,←eq]
  change (U.start:Int)+_=_+U.first
  unfold Join.contact
  omega

theorem Chain.track (h : Chain K w B q)
    (enter : (K.next w .first l).out≤B.first R)
    (close : Close K w B (K.next w .first l)) (tail : Tail P w (terminal B q))
    (pos : K.runs w=l++runs B q++r) (actual : U.Actual y) (mem : U.run∈runs B q) :
    ∃ Q, Q∈B::q ∧ U.run=Q.run ∧
      Trace K w Q U.prior (Join.contact K w l (B.first R)) U.start := by
  induction h generalizing l with
  | @final B good small =>
    have e : U.run=B.run := by simpa [runs] using mem
    rw [List.append_assoc] at pos
    exact ⟨B,List.mem_cons_self,e,trace_head good small enter close
      (show Tail P w B from tail) (r:=r) pos actual e⟩
  | @cons B Q q m small free many h ih =>
    have valid := K.run_valid w
    rw [pos] at valid
    have ready := valid.split.1.split.2.ready
    have early := m.next many (by unfold Small at small;have := K.scales;omega) enter free ready
    have pass : (K.next w .first (l++[B.run])).out≤Q.first R := by
      rw [Control.next_append];exact early
    change U.run∈B.run::runs Q q at mem
    rcases List.mem_cons.mp mem with e|m'
    · rw [List.append_assoc] at pos
      exact ⟨B,List.mem_cons_self,e,trace_head m.left small enter close
        (P:=P) (Or.inr ⟨_,m,many⟩) (r:=runs Q q++r) pos actual e⟩
    have pos' : K.runs w=(l++[B.run])++runs Q q++r := by
      simpa only [runs,List.map_cons,List.append_assoc,List.singleton_append] using pos
    obtain ⟨X,mem,e,z⟩ := ih pass (m.close P h.small _) tail pos' m'
    rw [m.transport small enter] at z
    exact ⟨X,List.mem_cons_of_mem _ mem,e,z⟩

end Group
end
end GSH.Mixed.Geom
