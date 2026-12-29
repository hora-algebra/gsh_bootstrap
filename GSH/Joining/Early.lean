module

public import GSH.Joining.Gap
public import GSH.Joining.Next

@[expose] public section

/-! Finding a literal boundary before the first hundred lengths of
the charged clock on both sides of an arbitrary high splice. -/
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

theorem common_text (h : Batch W w w' a b l r) (z : Slide R w w' a b)
    (values : Copies W w w' a b o o') (left : Ceiling a i p₁) (right : Ceiling b i p₂)
    (far : ∀ G∈l, a+i+4*g.d<G.lo)
    (valid : W.Valid w p₁ l) (T : Action A M V) :
    W.collar w T o p₁ (a+i) l=W.collar w' T o' p₂ (b+i) r := by
  cases h with
  | nil =>
    rw [Control.collar,Control.collar,z.raw (Nat.le_add_right _ _) z.first
      (show a+i+b=b+i+a by omega) z.extent]
  | @cons G G' l r h k =>
    have sep := far G List.mem_cons_self
    obtain ⟨x,y⟩ := left.cold h.ok sep
    obtain ⟨m,n⟩ := right.cold h.good (by have := h.pair.left;omega)
    have op : Inputs R G G' p₁ p₂ := ⟨x.trans m.symm,y.trans n.symm⟩
    have early : a≤G.input R p₁ := by
      have := h.strict
      have := h.ok.offset
      exact Nat.le_trans (by omega) valid.ready.port_trims.1
    have late : a≤(G.after W w p₁).out := by
      change a≤G.output W w p₁
      have := valid.ready.early
      omega
    rw [Control.collar,Control.collar,h.frame op,values _ _ h p₁ p₂,
      z.raw (Nat.le_add_right _ _) early (show a+i+b=b+i+a by omega) (h.input op),
      k.text z values (h.past op) valid.rest late]

theorem early (h : TwinSuffix T W w w' a b o o' t u)
    (wf : WellFormed L t) (wf' : WellFormed L u) :
    Common F t u (W.coord w a) (W.coord w' b) := by
  obtain ⟨l,r,s₁⟩ := BankSplit.exists_split a (W.runs_sorted w)
  obtain ⟨l',r',s₂⟩ := BankSplit.exists_split b (W.runs_sorted w')
  obtain ⟨i,bound,x,y,cost⟩ := covers (F:=F) h wf wf' s₁ s₂
  by_cases far : ∀ G∈r, a+i+4*g.d<G.lo
  · have far' : ∀ G∈r', b+i+4*g.d<G.lo := by
      intro G ok
      obtain ⟨good,strict⟩ := (s₂.actual rfl).mp ok
      obtain ⟨E,pair,yes,late⟩ := h.slide.symm.moves good strict
      have := far E ((s₁.actual rfl).mpr ⟨yes,late⟩)
      have := pair.left
      omega
    have batch : Batch W w w' a b r r' := Batch.guide (i:=0) h.slide
      (s₁.right (W.runs_sorted w)) (s₂.right (W.runs_sorted w'))
      (fun _ => s₁.actual rfl) (fun _ => s₂.actual rfl)
    obtain ⟨U,e,lx,lwf,tail⟩ := before h.left s₁ x bound far
    obtain ⟨V,f,rx,rwf,_⟩ := before h.right s₂ y bound far'
    rw [←common_text batch h.slide h.data x y far s₁.valid T] at f
    have p := cost.small (n:=i) (n₂:=100) (by decide) (Nat.le_refl _)
    exact ⟨i,U,V,_,p.1,p.2,e,f,lx,rx,lwf,rwf,tail⟩
  obtain ⟨G,some⟩ := Classical.not_forall.mp far
  obtain ⟨mem,bad⟩ := Classical.not_imp.mp some
  obtain ⟨good,lo⟩ := (s₁.actual rfl).mp mem
  obtain ⟨P,act,eq⟩ := Panel.at_run h.left.text good
  exact through h wf wf' cost bound act (by rw [eq];exact lo) (by rw [eq];omega)
end
end GSH.Joining
