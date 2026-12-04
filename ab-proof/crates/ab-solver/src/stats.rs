use std::sync::atomic::{AtomicU64, Ordering};

/// Thread-safe search and pruning statistics for publication-grade experiment logs.
#[derive(Default)]
pub struct SearchStats {
    pub states_explored: AtomicU64,
    pub canonical_states_stored: AtomicU64,
    pub memo_hits: AtomicU64,
    pub memo_misses: AtomicU64,
    pub pruned_cand_count: AtomicU64,
    pub pruned_info_bound: AtomicU64,
    pub pruned_cap_bound: AtomicU64,
    pub pruned_bucket_cap: AtomicU64,
    pub pruned_dominated: AtomicU64,
    pub guesses_total_before_sym: AtomicU64,
    pub guesses_after_sym: AtomicU64,
    pub base2_checks: AtomicU64,
    pub base3_checks: AtomicU64,
}

#[derive(Clone, Debug, Default)]
pub struct StatsSnapshot {
    pub states_explored: u64,
    pub canonical_states_stored: u64,
    pub memo_hits: u64,
    pub memo_misses: u64,
    pub pruned_cand_count: u64,
    pub pruned_info_bound: u64,
    pub pruned_cap_bound: u64,
    pub pruned_bucket_cap: u64,
    pub pruned_dominated: u64,
    pub guesses_total_before_sym: u64,
    pub guesses_after_sym: u64,
    pub base2_checks: u64,
    pub base3_checks: u64,
}

impl SearchStats {
    pub fn snapshot(&self) -> StatsSnapshot {
        StatsSnapshot {
            states_explored: self.states_explored.load(Ordering::Relaxed),
            canonical_states_stored: self.canonical_states_stored.load(Ordering::Relaxed),
            memo_hits: self.memo_hits.load(Ordering::Relaxed),
            memo_misses: self.memo_misses.load(Ordering::Relaxed),
            pruned_cand_count: self.pruned_cand_count.load(Ordering::Relaxed),
            pruned_info_bound: self.pruned_info_bound.load(Ordering::Relaxed),
            pruned_cap_bound: self.pruned_cap_bound.load(Ordering::Relaxed),
            pruned_bucket_cap: self.pruned_bucket_cap.load(Ordering::Relaxed),
            pruned_dominated: self.pruned_dominated.load(Ordering::Relaxed),
            guesses_total_before_sym: self.guesses_total_before_sym.load(Ordering::Relaxed),
            guesses_after_sym: self.guesses_after_sym.load(Ordering::Relaxed),
            base2_checks: self.base2_checks.load(Ordering::Relaxed),
            base3_checks: self.base3_checks.load(Ordering::Relaxed),
        }
    }

    #[inline]
    pub fn add_sym(&self, before: usize, after: usize) {
        self.guesses_total_before_sym
            .fetch_add(before as u64, Ordering::Relaxed);
        self.guesses_after_sym
            .fetch_add(after as u64, Ordering::Relaxed);
    }
}

/// Query exact OS peak resident memory (PeakWorkingSetSize on Windows) in bytes.
#[cfg(windows)]
pub fn peak_memory_bytes() -> u64 {
    #[repr(C)]
    struct ProcessMemoryCounters {
        cb: u32,
        page_fault_count: u32,
        peak_working_set_size: usize,
        working_set_size: usize,
        quota_peak_paged_pool_usage: usize,
        quota_paged_pool_usage: usize,
        quota_peak_non_paged_pool_usage: usize,
        quota_non_paged_pool_usage: usize,
        pagefile_usage: usize,
        peak_pagefile_usage: usize,
    }

    extern "system" {
        fn GetCurrentProcess() -> *mut std::ffi::c_void;
        fn K32GetProcessMemoryInfo(
            process: *mut std::ffi::c_void,
            ppsmem_counters: *mut ProcessMemoryCounters,
            cb: u32,
        ) -> i32;
    }

    unsafe {
        let mut pmc = std::mem::zeroed::<ProcessMemoryCounters>();
        pmc.cb = std::mem::size_of::<ProcessMemoryCounters>() as u32;
        let ok = K32GetProcessMemoryInfo(GetCurrentProcess(), &mut pmc, pmc.cb);
        if ok != 0 {
            pmc.peak_working_set_size as u64
        } else {
            0
        }
    }
}

#[cfg(not(windows))]
pub fn peak_memory_bytes() -> u64 {
    0
}
