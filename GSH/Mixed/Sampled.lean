module

public import GSH.Mixed.Selected

@[expose] public section

/-!
An instruction on the complete word may depend on its future.
A represented state supplies a finite label q and a remaining
word. To check the finite model one proves only the sampling
property of the next instruction, its legality, and the tests
of the destinations. Arbitrarily long successions of moves are
handled by Jump, without a bound on the number of payments.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section

structure Selection (A D : Type) where
  cut : List A → List A → D → Prop
  unique : ∀ x y z w d, x++y=z++w → cut x y d → cut z w d → x=z ∧ y=w

namespace Selection

variable {A D : Type}

def ordinal (P : D → List A → List A → Prop) (n : D → Nat) : Selection A D where
  cut x y d := Bilateral.At (P d) (n d) x y
  unique _ _ _ _ _ := Bilateral.unique

theorem ordinal_tests (P : D → List A → List A → Prop) (n : D → Nat)
    (small : Listed D) (test : ∀ d, Bilateral (P d)) :
    Bilateral (ordinal P n).cut :=
  Bilateral.families small fun i => Bilateral.at_index (test i) (n i)

end Selection

abbrev Instruction (Q D K V : Type) := V ⊕ D × K × Q

namespace Instruction
variable {Q D K V : Type}
theorem small (q : Listed Q) (d : Listed D) (k : Listed K) (v : Listed V) :
    Listed (Instruction Q D K V) := PacketSpec.sum_listed v (d.prod (k.prod q))
end Instruction

variable {A Q D K V S : Type} {I : Type}
  {rep : List A → Q → S → Prop} {value : S → V}

def Sampled (rep : List A → Q → S → Prop) (cmd : S → I) :=
  ∃ C : Capsule A, ∀ ⦃x y⦄, C.read x=C.read y → ∀ q s t,
    rep x q s → rep y q t → cmd s=cmd t

theorem Sampled.observe {cmd : S → I} (h : Sampled rep cmd) :
    ∃ f : List A → Q → Option I, Observable f ∧
      ∀ x q s, rep x q s → f x q=some (cmd s) := by
  obtain ⟨C,r⟩ := h
  let P (w : C.State) (q : Q) (i : I) :=
    ∃ x s, C.read x=w ∧ rep x q s ∧ cmd s=i
  let decode (w : C.State) (q : Q) : Option I :=
    if e : ∃ i, P w q i then some e.choose else none
  refine ⟨fun x => decode (C.read x),(Observable.of_read C).map decode,?_⟩
  intro x q s xp
  have e : ∃ i, P (C.read x) q i := ⟨_,x,s,rfl,xp,rfl⟩
  dsimp only [decode]
  rw [dite_eq_left e]
  obtain ⟨y,t,yt,rt,et⟩ := e.choose_spec
  rw [←et,r yt q t s rt xp]

structure Machine (A Q D K V S : Type) where
  dest : Selection A D
  represents : List A → Q → S → Prop
  cmd : S → Instruction Q D K V
  pay : K → V → V
  value : S → V
  endValue : ∀ s v, cmd s=.inl v → value s=v
  transition : ∀ x q s d k r, represents x q s → cmd s=.inr (d,k,r) →
    ∃ y z t, x=y++z ∧ y≠[] ∧ dest.cut y z d ∧ represents z r t ∧ value s=pay k (value t)

namespace Machine
variable (C : Machine A Q D K V S)

def program (f : List A → Q → Option (Instruction Q D K V)) : Program A Q K V where
  halt x q v := f x q=some (.inl v)
  move y z q k r := ∃ d, f (y++z) q=some (.inr (d,k,r)) ∧ C.dest.cut y z d
  pay := C.pay

theorem rule {f : List A → Q → Option (Instruction Q D K V)}
    (valid : ∀ x q s, C.represents x q s → f x q=some (C.cmd s)) :
    (C.program f).Rule S C.represents C.value := by
  constructor
  · intro x q s a
    cases h : C.cmd s with
    | inl v => exact .inl ⟨v,(valid _ _ _ a).trans (by rw [h])⟩
    | inr r =>
      obtain ⟨d,k,r⟩ := r
      obtain ⟨y,z,t,rfl,n,c,_⟩ := C.transition _ _ _ _ _ _ a h
      exact .inr ⟨y,z,k,r,rfl,n,d,(valid _ _ _ a).trans (by rw [h]),c⟩
  · intro x q s v a b
    have e : C.cmd s=.inl v := Option.some.inj ((valid _ _ _ a).symm.trans b)
    exact C.endValue _ _ e
  · intro y z q s k r a _ b
    obtain ⟨d,e,m⟩ := b
    have hit : C.cmd s=.inr (d,k,r) := Option.some.inj ((valid _ _ _ a).symm.trans e)
    obtain ⟨u,v,t,eq,_,c,rt,val⟩ := C.transition _ _ _ _ _ _ a hit
    obtain ⟨rfl,rfl⟩ := C.dest.unique _ _ _ _ _ eq m c
    exact ⟨t,rt,val⟩

theorem finite (hq : Listed Q) (hv : Listed V)
    (dest : Bilateral C.dest.cut) (step : Sampled C.represents C.cmd) :
    ∃ D : Capsule A, ∀ x y, D.View x y → ∀ w q s t,
      C.represents (x++w) q s → C.represents (y++w) q t → C.value s=C.value t := by
  obtain ⟨f,h,o⟩ := step.observe
  apply (C.rule o).readings _ hq hv
  constructor
  · exact h.map (fun a q v => a q=some (.inl v))
  · exact (Bilateral.joined h).two dest
      (fun a c q k r => ∃ d, a q=some (.inr (d,k,r)) ∧ c d)

end Machine
end
end GSH.Mixed.Cold
