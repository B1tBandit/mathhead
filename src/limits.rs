use std::{
    alloc::{GlobalAlloc, Layout, System},
    io::{Write, stderr},
    process::exit,
    sync::atomic::{AtomicIsize, Ordering::Relaxed},
};

// What one question may take. Anything past these ends in a plain error, never in a crash or a full computer
pub const TOKENS: usize = 100_000;
pub const STACK: usize = 512 << 20;
const MEMORY: isize = 4 << 30;

// The tests ask many questions in one process, so only the command sets the limit
static LEFT: AtomicIsize = AtomicIsize::new(isize::MAX);

pub fn limit_memory() {
    LEFT.store(MEMORY, Relaxed);
}

fn take(size: usize) {
    let size = size as isize;
    if LEFT.fetch_sub(size, Relaxed) < size {
        // Printing may ask for memory too
        LEFT.store(isize::MAX / 2, Relaxed);
        // An allocator must never unwind, even if the error stream is closed.
        let _ = stderr()
            .write_all(b"mathhead: This takes more than 4 GB of memory. Ask for less at once\n");
        exit(1);
    }
}

fn give_back(size: usize) {
    LEFT.fetch_add(size as isize, Relaxed);
}

struct Meter;

#[global_allocator]
static METER: Meter = Meter;

// SAFETY: every call goes to the system allocator as it came in. The rest only counts
unsafe impl GlobalAlloc for Meter {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        take(l.size());
        unsafe { System.alloc(l) }
    }

    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        take(l.size());
        unsafe { System.alloc_zeroed(l) }
    }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        give_back(l.size());
        unsafe { System.dealloc(p, l) }
    }

    unsafe fn realloc(&self, p: *mut u8, l: Layout, size: usize) -> *mut u8 {
        take(size);
        give_back(l.size());
        unsafe { System.realloc(p, l, size) }
    }
}
