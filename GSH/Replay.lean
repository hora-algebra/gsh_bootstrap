module

public import GSH.Divergence

@[expose] public section

/-!
Chapter 4.6. The right side may check a list, not a single guessed
tuple. For a replay from level j, entry j may have *any* monoid value.
Its second component is checked. All later entries, including the last,
are exactly determined by the restarted recursion.
-/

set_option autoImplicit false
namespace GSH.Scan
open Trial

variable {M : Type} {n j k : Nat} {g : Int → Int → M} {endAt : Int}
    {a b : Path} {P : Process}

def tape (g : Int → Int → M) (a : Path) (n : Nat) : Tape (M × Bool) n :=
  fun i => edge g a i.val

def last (g : Int → Int → M) (endAt : Int) (a : Path) (n : Nat) : M × Bool :=
  (g (a n).rep endAt,(a n).bit)

structure Replay (P : Process) (g : Int → Int → M) (endAt : Int)
    (a b : Path) (j : Nat) (v : Tape (M × Bool) n) (z : M × Bool) : Prop where
  run : P.Run b j n
  earlier : ∀ i : Fin n, i.val < j → v i=edge g a i.val
  bit : ∀ i : Fin n, i.val=j → (v i).2=((a j).bit ^^ (b (j+1)).bit)
  later : ∀ i : Fin n, j < i.val → v i=edge g b i.val
  terminal : z=last g endAt b n

theorem actual (h : P.Valid a 0 n) (lt : j < n) :
    Replay P g endAt a a j (tape g a n) (last g endAt a n) :=
  ⟨h.run lt,fun _ _ => rfl,fun i e => by simp [tape,edge,e],
    fun _ _ => rfl,rfl⟩

namespace Replay
variable {v : Tape (M × Bool) n} {z : M × Bool}
  (h : P.Valid a 0 n) (le : j+4 < n)
  (p : Replay P g endAt a b j v z)

include h le p in
theorem same_first (x : (tape g a n ⟨j,by omega⟩)=v ⟨j,by omega⟩) :
    (a (j+1)).raw=(b (j+1)).raw := by
  have e := congrArg Prod.snd x
  rw [p.bit _ rfl] at e
  have q : (a (j+1)).bit=(b (j+1)).bit := Bool.xor_right_inj.mp e
  exact Classical.byContradiction fun d =>
    (Process.twin (h.run (j:=j) (by omega)) p.run (i:=j) (by omega) (by omega) d).2 q

include h le p in
theorem same_late (e : (a (j+1)).raw=(b (j+1)).raw) (i : Fin n) (l : j+1 < i.val) :
    tape g a n i=v i := by
  rw [p.later _ (by omega)]
  have r := h.run (j:=j) (by omega)
  unfold tape edge
  rw [r.converge p.run (by omega) e l (by omega),
      r.converge p.run (by omega) e (show j+1<i.val+1 by omega) (by omega)]

include h le p in
theorem same_terminal (e : (a (j+1)).raw=(b (j+1)).raw) :
    z=last g endAt a n := by
  have r := h.run (j:=j) (by omega)
  rw [p.terminal]
  unfold last
  rw [r.converge p.run (by omega) e (show j+1 < n by omega) (by omega)]

include h le p in
theorem first_change (e : tape g a n ≠ v) :
    ∃ i : Fin n, (i.val=j ∨ i.val=j+1) ∧ tape g a n i ≠ v i := by
  apply Classical.byContradiction
  intro f
  have eq (i : Fin n) (p : i.val=j ∨ i.val=j+1) : tape g a n i=v i :=
    Classical.byContradiction fun d => f ⟨i,p,d⟩
  have d := same_first h le p (eq ⟨j,by omega⟩ (.inl rfl))
  apply e
  funext i
  rcases Nat.lt_trichotomy i.val j with s|s|s
  · exact (p.earlier _ s).symm
  · exact eq _ (.inl s)
  · by_cases a : i.val=j+1
    · exact eq _ (.inr a)
    · exact same_late h le p d _ (by omega)

include h le p in
theorem classification (stop : Stop n (P.stopping n) j k) :
    (v=tape g a n ∧ z=last g endAt a n ∧ (a (j+1)).raw=(b (j+1)).raw ∧
      ∀ i, j < i → i < n → a (i+1)=b (i+1))
    ∨ Changed (tape g a n) v j k := by
  by_cases e : tape g a n = v
  · have d := same_first h le p (congrFun e _)
    refine .inl ⟨e.symm,same_terminal h le p d,d,?_⟩
    exact fun i l u => (h.run (j:=j) (by omega)).converge p.run (by omega) d
      (show j+1 < i+1 by omega) (by omega)
  · refine .inr ⟨stop.fromStart,first_change h le p e,?_⟩
    intro i d
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false]
    apply Classical.byContradiction
    intro f
    apply d
    by_cases x : i.val<j
    · exact (p.earlier _ x).symm
    · rw [p.later _ (by omega)]
      exact Process.edge_outside (i:=i.val) (h.run (j:=j) (by omega)) p.run stop
        g (by omega) i.isLt (by omega)

end Replay
end GSH.Scan
