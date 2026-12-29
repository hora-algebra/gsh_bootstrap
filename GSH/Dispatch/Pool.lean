module

public import GSH.Dispatch.Absolute
public import GSH.Pinning.Batch

@[expose] public section

/-!
Functional choice of all the spares. The bound is on a
separate pool per request. It permits other exclusions from
the pool even if some of those attempts are undefined.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed.PacketSpec Beacon Orbit Tuning Mix.Residues
open scoped Classical
noncomputable section
variable {A M V : Type} {p : Param} {U : Tables p} {n : Nat} {D : Ports U n}
    {L : Lamp A} {a : Factors L} {f g : High.Line A} {d b c z t j k ε q l r δ : Int}
open Mix.Budgets

def reserve (n : Nat) (k : Int) := n*(4*k.toNat+1)
def many (n : Nat) (k : Int) (Q : Int → Prop) :=
  ∀ H, Mix.Small H (reserve n k) → ∃ x, Q x ∧ ¬ H x

theorem abundant {m y : Nat} {bad : Fin m → Prop} (small : Mix.Small bad y)
    (room : y+reserve n k < m) {Q : Int → Prop} {R : Fin m → Int → Prop}
    (supply : ∀ i, ¬bad i → ∃ x, R i x ∧ Q x)
    (distinct : ∀ i j x, R i x → R j x → i=j) :
    many n k Q := by
  intro H h
  have costs : Mix.Small (fun i => ∃ x, H x ∧ R i x) (reserve n k) := by
    have e := h.bind (r:=fun x i => R i x)
      (fun x _ => Mix.Small.unique (fun i j => distinct i j x))
    rw [Nat.mul_one] at e
    exact e
  obtain ⟨i,_,ok⟩ := (small.or costs).avoid (Count.fin_nd _) (by simpa)
  obtain ⟨x,u,v⟩ := supply i (fun e => ok (.inl e))
  exact ⟨x,v,fun z => ok (.inr ⟨_,z,u⟩)⟩

theorem together (h : 0≤k) {Q : Fin n → Int → Prop}
    (supply : ∀ i, many n k (Q i)) :
    ∃ x : Fin n → Int, Channel.Separate k x ∧ ∀ i, Q i (x i) := by
  suffices e : ∀ l : List (Fin n), l.Nodup → l.length≤n → ∃ x : Fin n → Int,
      (∀ i, i∈l → Q i (x i)) ∧
      ∀ i j, i∈l → j∈l → i≠j → safe k.toNat (x i) (x j) by
    obtain ⟨x,v,u⟩ := e _ (Count.fin_nd _) (by simp)
    refine ⟨x,?_,fun i => v i (Count.fin_mem i)⟩
    intro i j lo hi
    by_cases eq : i=j
    · exact eq
    have z := u i j (Count.fin_mem i) (Count.fin_mem j) eq
    unfold safe at z
    omega
  intro l
  induction l with
  | nil => exact fun _ _ => ⟨fun _ => 0,by simp⟩
  | cons i l ih =>
    intro nd room
    obtain ⟨unused,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨x,v,u⟩ := ih nd (by simp at room;omega)
    let gone (j : Fin n) (c : Int) := ¬safe k.toNat c (x j)
    have small := Mix.Small.overList (r:=gone) (n:=4*k.toNat+1) l (by
      intro j _
      apply (Mix.Rows.int_range (x j-2*(k.toNat:Int)) (4*k.toNat+1)).implies
      intro c h
      unfold gone safe at h
      omega)
    have le : l.length≤n := by simp at room;omega
    obtain ⟨c,a,no⟩ := supply i _ (small.mono (Nat.mul_le_mul_right _ le))
    have away (j : Fin n) (e : j∈l) : safe k.toNat c (x j) :=
      Classical.byContradiction (fun bad => no ⟨j,e,bad⟩)
    have ne (j : Fin n) (e : j∈l) : j≠i := fun h => unused (h ▸ e)
    refine ⟨fun j => if j=i then c else x j,?_,?_⟩
    · intro j w
      rcases List.mem_cons.mp w with rfl|m
      · simpa
      · simpa only [ite_eq_right (ne j m)] using v _ m
    intro y z l' r' diff
    rcases List.mem_cons.mp l' with eq|g <;> rcases List.mem_cons.mp r' with f|b
    · exact (diff (eq.trans f.symm)).elim
    · simpa only [ite_eq_left eq,ite_eq_right (ne _ b)] using away _ b
    · simp only [ite_eq_left f,ite_eq_right (ne _ g)]
      exact Or.symm (away _ g)
    simp only [ite_eq_right (ne _ g),ite_eq_right (ne _ b)]
    exact u _ _ g b diff

end
end GSH.Dispatch
