// Start-up for callers outside Lean: one call starts the Lean runtime and the module.
#include <lean/lean.h>

// In the Lean runtime but not in lean.h.
void lean_initialize_runtime_module(void);
void lean_io_mark_end_initialization(void);
void lean_initialize_thread(void);

lean_object* initialize_zektor_x2dverified_ZektorVerified(uint8_t builtin);

// 1 when ready. Call once, before any other zv_ function.
LEAN_EXPORT uint8_t zv_init(void) {
  lean_initialize_runtime_module();
  lean_object* result = initialize_zektor_x2dverified_ZektorVerified(1);
  if (!lean_io_result_is_ok(result)) {
    lean_io_result_show_error(result);
    lean_dec_ref(result);
    return 0;
  }
  lean_dec_ref(result);
  lean_io_mark_end_initialization();
  return 1;
}

// Call once on each thread not started by Lean before it calls into Lean (the IPv6 functions allocate).
LEAN_EXPORT void zv_thread_init(void) { lean_initialize_thread(); }
