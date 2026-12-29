module

public import GSH.OneStage
public import GSH.Stages.Interface
public import GSH.Mix.FilterBook

@[expose] public section

/-!
Finite types, public history and the two conventions for cyclic tolerance.
The statements here work also for stages with empty alphabets.
-/

set_option autoImplicit false
namespace GSH.Stages
open Pack Count
variable {s : Nat} {A B : Type} {F : A → Type} {E : Fin s → Type}

theorem listed_sigma (ha : Listed A) (hf : ∀ i, Listed (F i)) : Listed (Σ i, F i) := by
  obtain ⟨u,hu⟩ := ha
  let l i := (hf i).choose
  refine ⟨u.flatMap (fun i => (l i).map (Sigma.mk i)),?_⟩
  rintro ⟨i,x⟩
  exact List.mem_flatMap.mpr ⟨i,hu i,List.mem_map.mpr ⟨x,(hf i).choose_spec x,rfl⟩⟩

theorem listed_inj (hb : Listed B) (f : A → B)
    (inj : ∀ x y, f x=f y → x=y) : Listed A := by
  obtain ⟨r,hr⟩ := hb
  obtain ⟨l,_,h⟩ := Mix.Small.inverse
    (p:=fun _ : B => True) (r:=fun _ : A => True)
    (show Mix.Small (fun _ : B => True) r.length from ⟨r,by omega,fun y _ => hr y⟩)
    f (fun _ _ => trivial) (fun x y _ _ => inj x y)
  exact ⟨l,fun i => h i trivial⟩

theorem listed_pi (ha : Listed A) (hf : ∀ i, Listed (F i)) : Listed ((i : A) → F i) := by
  classical
  have names := (listed_sigma ha hf).opt
  obtain ⟨xs,hx⟩ := names
  obtain ⟨u,hu⟩ := ha
  have all : Listed (A → Option (Σ i, F i)) :=
    ⟨_,draws_full xs none u hx hu⟩
  apply listed_inj all (fun f i => some ⟨i,f i⟩)
  intro f g h
  funext i
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj (congrFun h i))).2

theorem listed_small (h : Listed A) : ∃ n, Mix.Small (fun _ : A => True) n := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l.length,l,by omega,fun x _ => hl x⟩

theorem ranked (h : Listed A) :
    ∃ n : Nat, ∃ f : A → Fin n, ∀ x y, f x=f y → x=y := by
  obtain ⟨l,hl⟩ := h
  have occ (x : A) : ∃ j : Fin l.length, l.get j=x := List.mem_iff_get.mp (hl x)
  obtain ⟨f,ef⟩ := Classical.axiomOfChoice occ
  exact ⟨_,f,fun x y h => (ef x).symm.trans ((congrArg l.get h).trans (ef y))⟩

theorem binary_ranked (h : Listed A) :
    ∃ n : Nat, ∃ f : A → Nat, (∀ x y, f x=f y → x=y) ∧ (∀ x, f x<2^n) := by
  obtain ⟨n,f,hf⟩ := ranked h
  exact ⟨n,fun x => (f x).val,fun x y e => hf x y (Fin.ext e),
    fun x => Nat.lt_trans (f x).isLt (Nat.lt_pow_self (by decide))⟩

theorem alphabet_listed (he : ∀ i, Listed (E i)) (k : Nat) :
    Listed (Alphabet E k) := listed_sigma (Listed.fin s) (fun i => (he i).prod (Listed.fin _))

theorem tag_listed (a : Parts s) : Listed (Tag a) :=
  listed_sigma (Listed.fin s) (fun i => (a i).tags)

theorem pos_listed (a : Parts s) : Listed (Pos a) :=
  listed_sigma (Listed.fin s) (fun i => ⟨_,(a i).all⟩)

/-- The next stage may use the *entire* public history constructed so
far, with no structural compatibility needed across unrelated histories. -/
theorem inductive_supply {P : ∀ i : Fin s, History i → Part → Prop}
    (build : ∀ i h, ∃ q, P i h q) : ∃ a : Parts s, ∀ i, P i (past a i) (a i) := by
  have w : WellFounded (fun i j : Fin s => i<j) :=
    InvImage.wf Fin.val Nat.lt_wfRel.wf
  let step (i : Fin s) (h : History i) := (build i h).choose
  let a := w.fix (C:=fun _ => Part) step
  refine ⟨a,?_⟩
  intro i
  have e : a i=step i (past a i) := w.fix_eq step i
  rw [e]
  exact (build i _).choose_spec

variable {m x y δ : Int}

theorem to_carry (h : GSH.Close m δ x y) : Mix.Carry.Close m y x δ := by
  obtain ⟨e,l,u,k⟩ := h
  obtain ⟨t,g⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp k)
  rw [Int.mul_comm] at g
  exact ⟨t,by omega,by omega⟩

theorem basic_signed (h : Digit m x) : Signed m x := by
  unfold Signed Digit at *
  omega

end GSH.Stages
