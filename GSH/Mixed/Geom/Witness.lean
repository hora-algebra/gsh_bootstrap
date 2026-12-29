module

public import GSH.Mixed.Geom.Panel

@[expose] public section

/-!
Every real output including a passive coincident one is witnessed
by its unique chronological step. Conversely every enumerated
support has its panel on the actual projected tape.
-/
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
namespace Control
variable {l r q : List (Run α)} {n : Nat} {k : Kind} {h : Fin (3*g.d+1)} {data : D}
  {y : Run α → Prior → D} {b : Int}

def before (K : Control R) (w : Word α) (T : Action α M V) (y : Run α → Prior → D)
    (p : Prior) (l : List (Run α)) (F : Run α) :=
  K.interval w T y p l (F.input R (K.next w p l))

theorem panel_eq (K : Control R) (w : Word α) (T : Action α M V) (y : Run α → Prior → D)
    (p : Prior) (l r : List (Run α)) (F : Run α) (n : Nat) :
    let a := K.next w p l
    K.interval w T y p (l++F::r) n =
      K.before w T y p l F ++ (F.frame K w a T (y F a)).emit ++
        K.interval w T y (F.after K w a) r n := by
  rw [interval_append,interval_cons,before,step]
  simp only [interval,List.append_assoc]

def panel (T : Action α M V) (y : Run α → Prior → D)
    (valid : K.Valid w p (l++F::r)) (n : Nat) :
    Panel K w T (K.interval w T y p (l++F::r) n) where
  run := F
  prior := K.next w p l
  data := y F (K.next w p l)
  left := K.before w T y p l F
  rest := K.interval w T y (F.after K w (K.next w p l)) r n
  ok := valid.split.2.ready
  text := K.panel_eq w T y p l r F n

theorem on_tape (a : F.Yes R w (2*K.pre)) (T : Action α M V) (y : Run α → Prior → D) :
    ∃ B : Panel K w T (K.project w T y), B.run=F ∧ B.data=y F B.prior := by
  obtain ⟨l,r,e⟩ := List.append_of_mem ((K.mem_runs w).mpr a)
  have valid := K.run_valid w
  rw [project,e]
  rw [e] at valid
  exact ⟨panel T y valid _,rfl,rfl⟩

theorem output_source (out : Finished (K.interval w T y p q n) b k h data v) :
    ∃ l F r, q=l++F::r ∧
      let a := K.next w p l
      let f := F.frame K w a T (y F a)
      b=width (K.before w T y p l F)+f.writing.length ∧
      k=f.kind ∧ h=f.endTrim ∧ data=y F a ∧ v=K.interval w T y (F.after K w a) r n := by
  induction q generalizing p b with
  | nil =>
    rw [interval,stream,List.nil_append] at out
    exact (NoExit.plain _ out).elim
  | cons F q ih =>
    rw [interval_cons] at out
    rcases out.split with ⟨u,here,rfl⟩|there
    · rw [step] at here
      rcases here.split with ⟨_,off,_⟩|out
      · exact (NoExit.plain _ off).elim
      obtain ⟨z,rfl,rfl,rfl,rfl⟩ := out.emit
      exact ⟨[],F,q,rfl,by
        dsimp only [before,interval,stream,next,List.nil_append]
        omega,rfl,rfl,rfl,rfl⟩
    · obtain ⟨l,X,r,rfl,whereAt,e,ej,d,ev⟩ := ih there
      refine ⟨F::l,X,r,rfl,?_,e,ej,d,ev⟩
      dsimp only [before,next]
      rw [interval_cons,width_append]
      unfold before at whereAt
      omega

theorem witnessed (valid : K.Valid w p q) (out : Finished (K.interval w T y p q n) b k h data v) :
    ∃ B : Panel K w T (K.interval w T y p q n), B.run∈q ∧
      b=B.stop ∧ k=B.frame.kind ∧ h=B.frame.endTrim ∧ data=B.data ∧ v=B.rest := by
  obtain ⟨l,F,r,rfl,place,kind,trim,stored,tail⟩ := output_source out
  refine ⟨panel T y valid n,by change F∈l++F::r; simp,?_,kind,trim,stored,tail⟩
  change b=(endAt (K.before w T y p l F) _ : Int)
  rw [endAt,Int.natCast_add]
  exact place

theorem from_project (out : Finished (K.project w T y) b k h data v) :
    ∃ B : Panel K w T (K.project w T y), B.run∈K.runs w ∧
      b=B.stop ∧ k=B.frame.kind ∧ h=B.frame.endTrim ∧ data=B.data ∧ v=B.rest :=
  witnessed (K.run_valid w) out

end Control
end
end GSH.Mixed.Geom
