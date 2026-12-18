import SVM.SBPF.Execute

namespace SVM.SBPF

open SVM.SBPF.Memory

/-- A writable region is also covered by a data region: `containsWritable`
implies `containsRange` for the same `[addr, addr + len)`. -/
theorem RegionTable.containsRange_of_containsWritable (rt : RegionTable) (addr len : Nat)
    (h : rt.containsWritable addr len = true) : rt.containsRange addr len = true := by
  unfold RegionTable.containsWritable at h
  unfold RegionTable.containsRange
  rcases List.any_eq_true.mp h with ⟨r, hr, hpred⟩
  exact List.any_eq_true.mpr ⟨r, hr, by
    simp only [Bool.and_eq_true] at hpred ⊢
    exact ⟨hpred.1.1, hpred.2⟩⟩

/-- Reading back a U16 from the address it was just written to yields the
    original value (the U16 case missing from the coherence theorems). -/
theorem readU16_writeU16_same (mem : Mem) (addr val : Nat) (h : val < 2 ^ 16) :
    readU16 (writeU16 mem addr val) addr = val := by
  unfold readU16
  show (writeU16 mem addr val).read addr % 256 +
       (writeU16 mem addr val).read (addr + 1) % 256 * 0x100 = val
  rw [writeU16_read_at_0, writeU16_read_at_1]
  omega

end SVM.SBPF

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hcr := SVM.SBPF.RegionTable.containsRange_of_containsWritable s.regions _ _ writable
  let m' := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
    (s.regs.get src % 2 ^ (w.bytes * 8)) w
  have hstx : step (.stx w dst off src) s = { s with mem := m', pc := s.pc + 1 } := by
    simp only [step]
    rw [if_pos writable]
  rw [hstx]
  let rd := readByWidth m' (effectiveAddr (s.regs.get dst) off) w
  have hldx : step (.ldx w dst' src' off') { s with mem := m', pc := s.pc + 1 } =
      { s with regs := s.regs.set dst' rd, mem := m', pc := s.pc + 2 } := by
    simp only [step]
    rw [show effectiveAddr (({ s with mem := m', pc := s.pc + 1 } : State).regs.get src') off' =
        effectiveAddr (s.regs.get dst) off from by rw [sameAddr]]
    rw [if_pos hcr]
  rw [hldx]
  show (s.regs.set dst' rd).get dst' =
    s.regs.get src % 2 ^ (w.bytes * 8)
  rw [RegFile.get_set_self _ _ _ notFp]
  show readByWidth (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
      (s.regs.get src % 2 ^ (w.bytes * 8)) w) (effectiveAddr (s.regs.get dst) off) w =
    s.regs.get src % 2 ^ (w.bytes * 8)
  cases w with
  | byte  => exact readU8_writeU8_same _ _ _ (Nat.mod_lt _ (by decide))
  | half  => exact readU16_writeU16_same _ _ _ (Nat.mod_lt _ (by decide))
  | word  => exact readU32_writeU32_same _ _ _ (Nat.mod_lt _ (by decide))
  | dword => exact readU64_writeU64_same _ _ _ (Nat.mod_lt _ (by decide))
