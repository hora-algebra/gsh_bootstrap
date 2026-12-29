module

public import GSH.Joining.Span

@[expose] public section

/-! The last output and alignment of a support starting on the
old side of a cut both occur before a point of small cost. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Dispatch
variable {B₀ : Board K H Y g.d} {θ : Nat}
open GSH.Sites
variable {G G' : Run A} {l m r l' r' : List (Run A)}
  {v v' : Tape A M Y g.d} {p₁ p₂ : Prior} {U : Panel W w T t}

def Ceiling (a k : Nat) (p : Prior) :=
  p.out≤a+k ∧ ∀ r, p.last=some r → r≤a+k

theorem Ceiling.more (h : Ceiling a k p₁) (le : k≤i) :
    Ceiling a i p₁ := by
  obtain ⟨x,y⟩ := h
  exact ⟨by omega,fun r e => by have := y _ e;omega⟩

theorem Ceiling.cold (h : Ceiling a k p₁) (yes : G.Yes R w d)
    (far : a+k+4*g.d<G.lo) : G.entry R p₁=0 ∧ p₁.near (G.start R) g.d=false := by
  have := yes.offset
  have := h.1
  refine ⟨yes.first_input (by omega),?_⟩
  unfold Prior.near
  cases e : p₁.last with
  | none => rfl
  | some r =>
    have := h.2 _ e
    simp only [decide_eq_false_iff_not]
    omega

theorem cover_one (h : Viewing F t u w a j j') (bank : Bank W w a)
    (v : BankSplit a (W.runs w) l r) :
    ∃ i, i≤curb g ∧ Ceiling a i (W.next w .first l) ∧ Pair F t u j j' i 43 := by
  have valid := W.run_valid w
  rw [v.append] at valid
  rcases List.eq_nil_or_concat l with rfl|⟨l',G,e⟩
  · exact ⟨0,Nat.zero_le _,⟨Nat.zero_le _,fun _ e => by contradiction⟩,
      (Pair.zero ..).small (by decide) (Nat.le_refl _)⟩
  rw [List.concat_eq_append] at e
  subst l
  have early := v.old G (by simp)
  have yes := (W.mem_runs w).mp (show G∈W.runs w by rw [v.append];simp)
  have := bank.stop G yes early
  have := W.wide
  have := g.positive
  have := yes.inner (by omega)
  have := valid.split.1.split.2.ready.early.2.2.2
  have := allowances g
  refine ⟨G.hi-a,by omega,?_,?_⟩
  · rw [Control.next_append]
    change Ceiling a _ (G.after W w (W.next w .first l'))
    unfold Ceiling Run.after
    dsimp only
    exact ⟨by omega,by intro r eq;obtain rfl := Option.some.inj eq;omega⟩
  by_cases short : G.hi≤a
  · exact (Pair.zero ..).small (by decide) (by omega)
  exact h.advance yes (i:=0) (by omega) (by omega) (by omega) (Pair.zero ..)

theorem covers (h : TwinSuffix T W w w' a b o o' t u)
    (wf : WellFormed L t) (wf' : WellFormed L u)
    (v : BankSplit a (W.runs w) l r) (v' : BankSplit b (W.runs w') l' r') :
    ∃ i, i≤curb g ∧ Ceiling a i (W.next w .first l) ∧
      Ceiling b i (W.next w' .first l') ∧ Pair F t u (W.coord w a) (W.coord w' b) i 43 := by
  obtain ⟨i,mi,xi,li⟩ := cover_one (viewing (F:=F) h wf wf') h.left.bank v
  obtain ⟨k,mk,xk,lk⟩ := cover_one (viewing (F:=F) h.symm wf' wf) h.right.bank v'
  by_cases le : i≤k
  · exact ⟨k,mk,xi.more le,xk,lk.symm⟩
  exact ⟨i,mi,xi,xk.more (by omega),li⟩
end
end GSH.Joining
