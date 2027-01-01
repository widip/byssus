"""Work of the compiler that doesn't depend on other work, on all processors."""
from __future__ import annotations

import gc
import multiprocessing
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from concurrent.futures.process import BrokenProcessPool
from typing import Any, Callable

JOBS: list[Callable[[], Any]] = []


def side_by_side(jobs: list[Callable[[], Any]]) -> list[Any]:
    """What these give, in this order. Each processor starts with a copy of everything that is here now, so nothing has to be sent there,
    and what a job changes is not seen here: only what it gives comes back."""
    many = min(len(jobs), os.cpu_count() or 1)
    if many < 2 or sys.platform != 'linux':
        return [job() for job in jobs]
    JOBS[:] = jobs
    gc.freeze()                                  # so that looking for what can be freed doesn't make copies of all of it
    try:
        with ProcessPoolExecutor(many, multiprocessing.get_context('fork')) as pool:
            return list(pool.map(done, range(len(jobs))))
    except BrokenProcessPool:                    # the system stopped one of them, because there was no memory left
        return [job() for job in jobs]
    finally:
        gc.unfreeze()
        JOBS.clear()


def done(i: int) -> Any:
    return JOBS[i]()
